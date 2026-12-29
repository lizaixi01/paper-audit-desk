"""MaxLean 请求与整次调用分开统计。所有响应均由离线替身提供。"""
from concurrent.futures import ThreadPoolExecutor
from http import HTTPStatus
import json
import socket
import unittest
import urllib.error
from unittest.mock import Mock, patch

import maxlean_mcp as mcp
from test_maxlean_mcp import FakeMaxLeanServer, _http_err


OK = (200, {}, json.dumps({'result': {'content': [{'type': 'text', 'text': '{"status":"ok"}'}]}}))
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
        self.check_counts(c, mcp_post=4, mcp_post_init_reply=2, mcp_post_session_404=1, mcp_retry_recovered=1,
                          mcp_post_session_reply=1, mcp_rpc=1, mcp_rpc_reply=1, mcp_failed=0)
        send = Mock(side_effect=[_http_err(503, PRIVATE), OK])
        c = self.client(send)
        with patch.object(mcp.time, 'sleep') as pause:
            c.call_tool('lean_search')
        pause.assert_called_once_with(2.0)
        self.check_counts(c, mcp_post=2, mcp_post_direct_503=1, mcp_post_direct_reply=1, mcp_retry_recovered=1,
                          mcp_rpc=1, mcp_rpc_reply=1, mcp_failed=0)

    def test_identical_http_totals_do_not_imply_recovery(self):
        for second, third, recovered in ((OK, _http_err(500), 1), (_http_err(500), OK, 0)):
            c = self.client(Mock(side_effect=[_http_err(503), second, third]))
            with patch.object(mcp.time, 'sleep') as pause:
                for _ in range(2):
                    try:
                        c.call_tool('lean_search')
                    except mcp.MaxLeanError:
                        pass
            pause.assert_called_once()
            counts = self.check_counts(c, mcp_rpc=2, mcp_rpc_failed=1, mcp_rpc_reply=1, mcp_post=3,
                                       mcp_post_direct_503=1, mcp_post_direct_http_other=1,
                                       mcp_post_direct_reply=1, mcp_retry_recovered=recovered)
            self.assertEqual(summary(counts).get('retry_recovered', 0), recovered)

    def test_stale_or_error_reply_is_not_a_recovery(self):
        for outcome in ('invalid', 'error_reply'):
            ids = []
            def send(url, data, headers, timeout):
                ids.append(json.loads(data)['id'])
                if len(ids) == 1:
                    raise _http_err(503)
                rid = ids[0] if outcome == 'invalid' else ids[1]
                return 200, {}, json.dumps(dict(jsonrpc='2.0', id=rid, result=dict(isError=True)))
            c = self.client(send)
            with patch.object(mcp.time, 'sleep'):
                if outcome == 'invalid':
                    with self.assertRaises(mcp.MaxLeanError):
                        c.call_tool('lean_check')
                else:
                    self.assertTrue(c.call_tool('lean_check')['is_error'])
            self.assertNotEqual(*ids)
            stats = self.check_counts(c, mcp_rpc=1, mcp_post=2, mcp_retry_recovered=0)
            self.assertEqual(stats['mcp_rpc_' + outcome], 1)

    def test_stale_verified_reply_is_never_unwrapped_or_reused(self):
        calls = []
        def send(url, raw, headers, timeout):
            req = json.loads(raw)
            calls.append(req['id'])
            body = dict(jsonrpc='2.0', id=calls[0],
                        result=dict(structuredContent=dict(status='VERIFIED', text=PRIVATE)))
            return 200, {}, json.dumps(body)
        with patch.object(mcp.secrets, 'randbits', side_effect=[31, 43]):
            a, b = self.client(send), self.client(send)
        self.assertEqual(a.verify(code='import Mathlib')['status'], 'VERIFIED')
        with self.assertRaises(mcp.MaxLeanError) as exc:
            b.verify(code='import Mathlib')
        self.assertNotIn(PRIVATE, str(exc.exception))
        self.assertNotEqual(*calls)
        self.assertTrue(all(0 < x < 2**53 for x in calls))
        self.check_counts(b, mcp_rpc_invalid=1, mcp_post_direct_invalid=1, mcp_verify=0)

    def test_invalid_session_replies_cannot_install_a_session_id(self):
        for where in ('initialize', 'tools/call'):
            def send(url, raw, headers, timeout):
                req = json.loads(raw)
                bad = req['method'] == where
                rid = req['id'] + int(bad)
                return 200, {'Mcp-Session-Id': PRIVATE if bad else 'valid'}, json.dumps(
                    dict(jsonrpc='2.0', id=rid, result={}))
            c = self.client(send)
            with self.assertRaises(mcp.MaxLeanError):
                c.workspace_open({'Main.lean': 'import Mathlib'})
            self.assertEqual(c._sid, None if where == 'initialize' else 'valid')
            self.check_counts(c, mcp_rpc_reply=0, mcp_workspace=0)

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
                              (socket.timeout(PRIVATE), 'timeout'), (urllib.error.URLError(socket.timeout(PRIVATE)), 'timeout'),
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

    def test_standard_http_status_and_untrusted_status(self):
        c = self.client(Mock(return_value=(HTTPStatus.OK, {}, OK[2])))
        c.call_tool('lean_check')
        self.check_counts(c, mcp_post_direct_reply=1, mcp_rpc_reply=1)
        c = self.client(Mock(side_effect=_http_err(HTTPStatus.FORBIDDEN, PRIVATE)))
        for _ in range(2):
            with self.assertRaisesRegex(mcp.MaxLeanAuthError, '^HTTP 403$'):
                c.call_tool('lean_check')
        self.check_counts(c, mcp_post_direct_403=1, mcp_rpc_failed=1, mcp_rpc_skip_disabled=1)
        c = self.client(Mock(side_effect=_http_err(PRIVATE, PRIVATE)))
        with self.assertRaises(mcp.MaxLeanError) as exc:
            c.call_tool('lean_check')
        self.assertNotIn(PRIVATE, str(exc.exception))
        self.check_counts(c, mcp_post_direct_http_other=1, mcp_rpc_failed=1)

    def test_bad_envelopes_do_not_count_as_successful_replies(self):
        for text in ('[]', '{"result":null}', '{"result":{"isError":"false"}}',
                     '{"error":null}', '{"error":{},"result":{}}', '{"jsonrpc":"1.0","id":1,"result":{}}',
                     '{"jsonrpc":"2.0","id":true,"result":{}}', '{"jsonrpc":"2.0","id":999,"result":{}}',
                     'data: {"jsonrpc":"2.0","method":"notifications/progress"}\n\n'):
            with self.subTest(text=text):
                c = self.client(Mock(return_value=(200, {}, text)))
                with self.assertRaises(mcp.MaxLeanError):
                    c.rpc('tools/call', {'name': 'lean_check'})
                counts = self.check_counts(c, mcp_rpc_invalid=1, mcp_post_direct_invalid=1,
                                           mcp_rpc_reply=0, mcp_post_direct_reply=0)
                self.assertEqual(mcp.outcomes([{'calls': counts}])['status'], 'ok')

    def test_notification_after_result_and_nullable_generic_rpc(self):
        server = FakeMaxLeanServer(lambda *a: {'status': 'ok'}, sse=True)

        def send(url, raw, headers, timeout):
            req = json.loads(raw)
            if req['method'] == 'custom/null':
                return 200, {}, json.dumps({'jsonrpc': '2.0', 'id': req['id'], 'result': None})
            status, hdrs, text = server(url, raw, headers, timeout)
            if req['method'] == 'tools/call':
                text += 'data: {"method":"notifications/progress"}\n\n'
            return status, hdrs, text

        c = self.client(send)
        self.assertEqual(c.call_tool('lean_check')['status'], 'ok')
        self.assertIsNone(c.rpc('custom/null', {})['result'])
        self.check_counts(c, mcp_rpc_reply=2, mcp_post_direct_reply=1, mcp_post_session_reply=1,
                          mcp_post_init_reply=1, mcp_rpc_invalid=0)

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


def summary(*calls):
    return mcp.outcomes({'calls': item} for item in calls)


class OutcomesTests(unittest.TestCase):
    def test_normal_and_legacy(self):
        result = summary({'mcp_rpc': 2, 'mcp_rpc_reply': 1, 'mcp_rpc_failed': 1,
                          'mcp_post': 2, 'mcp_post_init_429': 1, 'mcp_post_direct_reply': 1,
                          'mcp_failed': 1, 'mcp_session_full': 1},
                         {'mcp_' + PRIVATE: 99, 'mcp_failed': 3}, {'other': 7})
        self.assertEqual(result, dict(
            status='ok', rows=3, observed=1, older_rows=1, older_failures=3, session_full=1,
            rpc=dict(total=2, outcomes={'reply': 1, 'failed': 1}),
            posts=dict(total=2, outcomes={'init_429': 1, 'direct_reply': 1})))
        self.assertEqual(summary()['status'], 'no_details')

    def test_legacy_null_and_untrusted_values(self):
        bad = [None, True, False, -1, 1.0, '2', PRIVATE, [PRIVATE], {PRIVATE: 1}]
        result = summary(*({'mcp_failed': n} for n in bad), {'mcp_failed': 2})
        self.assertEqual(result['status'], 'no_details')
        self.assertEqual(result['older_rows'], len(bad) + 1)
        self.assertEqual(result['older_failures'], 2)
        self.assertEqual(result['issues'], {'invalid_failed_rows': len(bad)})
        self.assertEqual(result['rpc'], dict(total=0, outcomes={}))
        self.assertNotIn(PRIVATE, repr(result))

    def test_short_row_keeps_denominator(self):
        result = summary({'mcp_rpc': 3, 'mcp_rpc_reply': 1, 'mcp_failed': 2})
        self.assertEqual(result['status'], 'partial')
        self.assertEqual(result['rpc'], dict(total=3, outcomes={'reply': 1, 'unknown': 2}))
        self.assertEqual(result['issues'], {'rpc_short_rows': 1, 'rpc_missing': 2})

    def test_recovery_is_a_subset_of_replies_in_same_row(self):
        result = summary({'mcp_rpc': 2, 'mcp_rpc_reply': 2},
                         {'mcp_rpc': 1, 'mcp_retry_recovered': 1},
                         {'mcp_rpc': 1, 'mcp_rpc_reply': 1, 'mcp_retry_recovered': True})
        self.assertNotIn('retry_recovered', result)
        self.assertEqual(result['issues']['invalid_retry_recovered_rows'], 2)
        self.assertEqual(result['rpc']['outcomes'], {'reply': 3, 'unknown': 1})

    def test_mismatches_do_not_cancel_or_taint_other_family(self):
        result = summary({'mcp_rpc': 3, 'mcp_rpc_reply': 1, 'mcp_post': 1, 'mcp_post_init_reply': 1},
                         {'mcp_rpc': 1, 'mcp_rpc_reply': 2, 'mcp_rpc_failed': 1, 'mcp_post': 2},
                         {'mcp_post': 0, 'mcp_post_direct_reply': 2})
        self.assertEqual(result['rpc'], dict(total=4, outcomes={'reply': 1, 'unknown': 3}))
        self.assertEqual(result['posts'], dict(total=3, outcomes={'init_reply': 1, 'unknown': 2}))
        self.assertEqual(result['issues'], dict(
            rpc_short_rows=1, rpc_missing=2, rpc_excess_rows=1, rpc_excess=2, rpc_conflicting=1,
            post_short_rows=1, post_missing=2, post_excess_rows=1, post_excess=2))

    def test_orphan_details_invalid_totals_and_unknown_keys(self):
        result = summary({'mcp_rpc_reply': 4, 'mcp_failed': 3},
                         {'mcp_rpc': True, 'mcp_rpc_failed': 2, 'mcp_post': -1, 'mcp_post_init_reply': 1},
                         {'mcp_rpc': 2, 'mcp_rpc_reply': '2', 'mcp_rpc_failed': -1,
                          'mcp_rpc_' + PRIVATE: 17, 'mcp_post': 1, 'mcp_post_direct_reply': True,
                          'mcp_post_init_429': [PRIVATE], 'mcp_post_' + PRIVATE: {PRIVATE: 2},
                          'mcp_session_full': PRIVATE, 123: PRIVATE})
        self.assertEqual(result['older_rows'], 0)
        self.assertEqual(result['observed'], 1)
        self.assertEqual(result['session_full'], 0)
        self.assertEqual(result['rpc'], dict(total=2, outcomes={'unknown': 2}))
        self.assertEqual(result['posts'], dict(total=1, outcomes={'unknown': 1}))
        self.assertEqual(result['issues'], dict(
            rpc_missing_total_rows=1, rpc_invalid_total_rows=1, rpc_unverified=6,
            post_invalid_total_rows=1, post_unverified=1, invalid_session_full_rows=1,
            invalid_key_rows=1, rpc_unknown_outcome_rows=1, post_unknown_outcome_rows=1,
            rpc_invalid_outcome_rows=1, post_invalid_outcome_rows=1, rpc_short_rows=1, post_short_rows=1,
            rpc_missing=2, post_missing=1))
        self.assertNotIn(PRIVATE, repr(result))
        malformed = mcp.outcomes([None, {'calls': PRIVATE}, {'calls': [PRIVATE]}])
        self.assertEqual(malformed['issues'], {'invalid_calls_rows': 3})
        self.assertNotIn(PRIVATE, repr(malformed))
