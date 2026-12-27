"""MaxLean 请求与整次调用分开统计。所有响应均由离线替身提供。"""
from concurrent.futures import ThreadPoolExecutor
import json
import unittest
import urllib.error
from unittest.mock import Mock, patch

import maxlean_mcp as mcp
from test_maxlean_mcp import FakeMaxLeanServer, _http_err, _mcp_tool_resp


OK = (200, {}, _mcp_tool_resp({'status': 'ok'}))
PRIVATE = 'example-sensitive-fragment'


class Outcomes(unittest.TestCase):
    def client(self, send, **kwargs):
        return mcp.MaxLeanClient(url=mcp.DEFAULT_MCP_URL, api_key='', user='tester',
                                 transport=send, **kwargs)

    def check_counts(self, c, **subset):
        stats = c.stats()
        for group in ('mcp_rpc', 'mcp_post'):
            self.assertEqual(stats.get(group, 0), sum(n for k, n in stats.items() if k.startswith(group + '_')))
        self.assertTrue(all(type(n) is int and n >= 0 for n in stats.values()))
        for key, n in subset.items():
            self.assertEqual(stats.get(key, 0), n, (key, stats))
        self.assertNotIn(PRIVATE, str(stats) + c.auth_error())
        return stats

    def test_direct_failures_and_local_cooldown(self):
        send = Mock(side_effect=[_http_err(429, PRIVATE, {'Retry-After': 30}), OK])
        c = self.client(send)
        with patch.object(mcp.time, 'time', return_value=100):
            for _ in range(2):
                with self.assertRaises(mcp.MaxLeanRateLimitError) as exc:
                    c.call_tool('lean_check')
                self.assertNotIn(PRIVATE, str(exc.exception))
        self.assertEqual(send.call_count, 1)
        with patch.object(mcp.time, 'time', return_value=131):
            self.assertEqual(c.call_tool('lean_check')['status'], 'ok')
        self.check_counts(c, mcp_rpc=3, mcp_rpc_failed=1, mcp_rpc_skip_cooldown=1, mcp_rpc_reply=1,
                          mcp_post=2, mcp_post_direct_429=1, mcp_post_direct_reply=1, mcp_failed=1)

    def test_session_quota_and_independent_calls(self):
        full = ('X' * 300) + 'sub_principal_limit_exceeded ' + PRIVATE
        send = Mock(side_effect=[(429, {'Retry-After': '30'}, full), OK])
        c = self.client(send)
        with patch.object(mcp.time, 'time', return_value=100):
            with self.assertRaises(mcp.MaxLeanRateLimitError) as exc:
                c.call_tool('lean_workspace')
            self.assertNotIn(PRIVATE, str(exc.exception))
        with patch.object(mcp.time, 'time', return_value=131):
            with self.assertRaises(mcp.MaxLeanRateLimitError):
                c.call_tool('lean_workspace')
            c.call_tool('lean_try')
        self.assertEqual(send.call_count, 2)
        self.check_counts(c, mcp_post=2, mcp_post_init_429=1, mcp_post_direct_reply=1,
                          mcp_rpc=3, mcp_session_full=1, mcp_rpc_skip_session_full=1, mcp_failed=1)
        c.reset()
        self.assertEqual(c.stats(), {})

    def test_recovered_http_failures_count_only_once_per_rpc(self):
        expired = FakeMaxLeanServer(lambda *a: {'status': 'ok'}, expire_once=True)
        c = self.client(expired)
        c.call_tool('lean_workspace')
        self.check_counts(c, mcp_post=4, mcp_post_init_reply=2, mcp_post_session_404=1,
                          mcp_post_session_reply=1, mcp_rpc=1, mcp_rpc_reply=1, mcp_failed=0)
        send = Mock(side_effect=[_http_err(503, PRIVATE), OK])
        c = self.client(send)
        with patch.object(mcp.time, 'sleep') as pause:
            c.call_tool('lean_search')
        pause.assert_called_once_with(2.0)
        self.check_counts(c, mcp_post=2, mcp_post_direct_503=1, mcp_post_direct_reply=1,
                          mcp_rpc=1, mcp_rpc_reply=1, mcp_failed=0)

    def test_auth_errors_and_transport_failures_do_not_echo_text(self):
        for code, suffix in ((401, '401'), (403, '403'), (503, '503'), (409, 'http_other')):
            with self.subTest(code=code):
                c = self.client(Mock(side_effect=_http_err(code, PRIVATE)))
                with self.assertRaises(mcp.MaxLeanError) as exc:
                    c.call_tool('lean_check', max_wait=0)
                self.assertNotIn(PRIVATE, str(exc.exception))
                self.assertIn(str(code), str(exc.exception))
                t = self.check_counts(c, mcp_post=1, mcp_rpc_failed=1, mcp_failed=1)
                self.assertEqual(t['mcp_post_direct_' + suffix], 1)
                if code in (401, 403):
                    with self.assertRaises(mcp.MaxLeanAuthError):
                        c.call_tool('lean_check')
                    self.check_counts(c, mcp_post=1, mcp_rpc_skip_disabled=1, mcp_failed=1)
        for error, suffix in ((TimeoutError(PRIVATE), 'timeout'), (urllib.error.URLError(TimeoutError(PRIVATE)), 'timeout'),
                              (OSError(PRIVATE), 'transport'), (ValueError(PRIVATE), 'invalid')):
            with self.subTest(error=type(error)):
                c = self.client(Mock(side_effect=error))
                with self.assertRaises(mcp.MaxLeanError) as exc:
                    c.call_tool('lean_try')
                self.assertNotIn(PRIVATE, str(exc.exception))
                t = self.check_counts(c, mcp_post=1, mcp_rpc_failed=1, mcp_failed=1)
                self.assertEqual(t['mcp_post_direct_' + suffix], 1)

    def test_local_rejections_never_inflate_post_totals(self):
        c = self.client(Mock(return_value=OK), rpm=2, concurrency=1)
        with patch.object(mcp.time, 'time', return_value=50):
            with self.assertRaises(TimeoutError):
                c.call_tool('lean_check', deadline=49)
            with patch.object(c._sem, 'acquire', return_value=False):
                with self.assertRaises(mcp.MaxLeanRateLimitError):
                    c.call_tool('lean_check')
            with self.assertRaises(mcp.MaxLeanRateLimitError):
                c.call_tool('lean_check', max_wait=0)
        self.check_counts(c, mcp_rpc=3, mcp_rpc_skip_deadline=1, mcp_rpc_skip_busy=1,
                          mcp_rpc_skip_rpm=1, mcp_post=0, mcp_failed=0)
        c.reset()
        with patch.object(mcp.time, 'time', side_effect=[50, 50, 60]):
            with self.assertRaises(mcp.MaxLeanError):
                c.call_tool('lean_try', deadline=55)
        self.check_counts(c, mcp_rpc=1, mcp_rpc_skip_deadline=1, mcp_post=0, mcp_failed=1)

    def test_rpc_error_is_distinct_from_transport_failure(self):
        error = {'code': -32603, 'message': PRIVATE}
        send = Mock(side_effect=[(200, {}, json.dumps({'error': error})), (200, {}, '{"result":{"isError":true}}')])
        c = self.client(send)
        with self.assertRaises(mcp.MaxLeanError) as exc:
            c.call_tool('lean_verify')
        self.assertNotIn(PRIVATE, str(exc.exception))
        self.assertTrue(c.call_tool('lean_verify')['is_error'])
        self.check_counts(c, mcp_rpc_error_reply=2, mcp_post_direct_reply=2, mcp_failed=0, mcp_rpc_failed=0)

    def test_concurrent_counts_and_snapshot_isolation(self):
        c = self.client(lambda *a: OK, rpm=120, concurrency=5)
        with ThreadPoolExecutor(max_workers=5) as pool:
            jobs = [pool.submit(c.call_tool, 'lean_search') for _ in range(75)]
            for task in jobs:
                task.result(timeout=3)
                self.check_counts(c)
        self.check_counts(c, mcp_post=75, mcp_rpc=75, mcp_rpc_reply=75, mcp_post_direct_reply=75).clear()
        self.check_counts(c, mcp_search=75)

    def test_offline_summary_keeps_legacy_counts_separate(self):
        old = {'calls': {'mcp_check': 5, 'mcp_failed': 2}}
        self.assertEqual(mcp.outcomes([old])['status'], 'no_details')
        c = self.client(Mock(side_effect=[_http_err(429, PRIVATE), OK]))
        with self.assertRaises(mcp.MaxLeanRateLimitError):
            c.call_tool('lean_check')
        fresh = {'calls': dict(c.stats(), mcp_post_direct_private=7, mcp_rpc_private=1)}
        d = mcp.outcomes([{}, old, fresh])
        self.assertEqual((d['rows'], d['observed'], d['older_rows'], d['older_failures']), (3, 1, 1, 2))
        self.assertEqual(d['rpc'], {'total': 1, 'outcomes': {'failed': 1}})
        self.assertEqual(d['posts'], {'total': 1, 'outcomes': {'direct_429': 1}})
        self.assertNotIn('private', json.dumps(d))
