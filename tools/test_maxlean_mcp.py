"""MaxLean Cloud MCP 客户端、审计台 AI 接入与可选云端校验后端的单元测试（全部通过 mock HTTP 传输离线运行）。"""
import email.message
import http.client
import io
import json
import os
import sys
import tempfile
import unittest
import urllib.error
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).parent))
import ai_desk  # noqa: E402
import lean_check  # noqa: E402
import lean_desk  # noqa: E402
import maxlean_mcp  # noqa: E402


def _http_err(code, body='', headers=None):
    hdrs = email.message.Message()
    for k, v in (headers or {}).items():
        hdrs[k] = str(v)
    return urllib.error.HTTPError('https://mock.maxlean/mcp', code, 'err', hdrs, io.BytesIO(body.encode('utf-8')))


def _mcp_tool_resp(obj, sse=False, req_id=2):
    payload = {'jsonrpc': '2.0', 'id': req_id, 'result': {'content': [{'type': 'text', 'text': json.dumps(obj, ensure_ascii=False)}]}}
    raw = json.dumps(payload, ensure_ascii=False)
    return f'event: message\ndata: {raw}\n\n' if sse else raw


class FakeMaxLeanServer:
    """可编程的离线 MaxLean Streamable HTTP + SSE 桩服务。"""

    def __init__(self, tool_handler, sse=False, expire_once=False):
        self.tool_handler = tool_handler
        self.sse = sse
        self.expire_once = expire_once
        self.calls = []
        self.init_count = 0
        self.sid = 'mcp-sid-1'

    def __call__(self, url, raw_bytes, headers, timeout):
        req = json.loads(raw_bytes.decode('utf-8'))
        method = req.get('method')
        self.calls.append((url, headers, req))
        if method == 'initialize':
            self.init_count += 1
            self.sid = f'mcp-sid-{self.init_count}'
            body = json.dumps({'jsonrpc': '2.0', 'id': req['id'], 'result': {'protocolVersion': '2025-03-26'}})
            return 200, {'Mcp-Session-Id': self.sid}, body
        if self.expire_once:
            self.expire_once = False
            raise _http_err(404, 'Session not found')
        if method == 'tools/call':
            name = req['params']['name']
            args = req['params'].get('arguments') or {}
            res = self.tool_handler(name, args, headers)
            return 200, {'Mcp-Session-Id': self.sid}, _mcp_tool_resp(res, sse=self.sse, req_id=req['id'])
        return 200, {'Mcp-Session-Id': self.sid}, json.dumps({'jsonrpc': '2.0', 'id': req['id'], 'result': {}})


class TestMaxLeanClient(unittest.TestCase):
    def tearDown(self):
        maxlean_mcp.reset()

    def test_configured_flags_and_local_url(self):
        with mock.patch.dict(os.environ, {}, clear=True):
            self.assertFalse(maxlean_mcp.configured())
        with mock.patch.dict(os.environ, {'MAXLEAN_API_KEY': 'mxl_test'}, clear=True):
            self.assertTrue(maxlean_mcp.configured())
        with mock.patch.dict(os.environ, {'MAXLEAN_ENABLED': '1'}, clear=True):
            self.assertTrue(maxlean_mcp.configured())
        with mock.patch.dict(os.environ, {'MAXLEAN_API_KEY': 'mxl_test', 'MAXLEAN_ENABLED': '0'}, clear=True):
            self.assertFalse(maxlean_mcp.configured())
        with mock.patch.dict(os.environ, {'MAXLEAN_MCP_URL': 'http://127.0.0.1:8787/mcp'}, clear=True):
            self.assertTrue(maxlean_mcp.configured())

    def test_extractors_match_live_rfc_v14_schema(self):
        tr = maxlean_mcp.extract_try_proof({'status': 'solved', 'committed': True, 'proof_script': 'rfl'})
        self.assertEqual(tr, {'solved': True, 'committed': True, 'tactic': 'rfl', 'code': ''})
        dis = maxlean_mcp.extract_disprove({
            'status': 'counterexample_found',
            'issue': '0 < 0 does not hold',
            'summary': 'COUNTEREXAMPLE FOUND for `bad_demo`: n := 0',
            'witnesses': ['n := 0'],
        })
        self.assertIn('n := 0', dis)
        self.assertIn('0 < 0', dis)
        # 绝不能把 no_counterexample 误判成找到反例！
        self.assertEqual(maxlean_mcp.extract_disprove({
            'status': 'no_counterexample',
            'summary': 'No counterexample or contradiction found',
        }), '')
        self.assertEqual(maxlean_mcp.extract_disprove({
            'status': 'no_counterexample_found',
            'summary': 'No counterexample found',
        }), '')

    def test_sanitize_blocks_host_paths_and_clamps_limits(self):
        with self.assertRaises(ValueError):
            maxlean_mcp.sanitize_tool_args('lean_check', {'host_path': '/etc/passwd'}, remote=True)
        with self.assertRaises(ValueError):
            maxlean_mcp.sanitize_tool_args('lean_workspace', {'action': 'export', 'dest_path': '/tmp/x'}, remote=True)
        with self.assertRaises(ValueError):
            maxlean_mcp.sanitize_tool_args('lean_workspace', {'action': 'sync'}, remote=True)
        clean = maxlean_mcp.sanitize_tool_args('lean_check', {'code': 'x', 'timeout_ms': 999999, 'budget_ms': 10}, remote=True)
        self.assertEqual(clean['timeout_ms'], 60_000)
        self.assertEqual(clean['budget_ms'], 100)
        ws = maxlean_mcp.sanitize_tool_args('lean_workspace', {'action': 'build', 'workers': 8}, remote=True)
        self.assertEqual(ws['workers'], 2)
        srch = maxlean_mcp.sanitize_tool_args('lean_search', {'queries': [f'q{i}' for i in range(30)]}, remote=True)
        self.assertEqual(len(srch['queries']), 20)

    def test_sse_headers_unicode_user_and_404_reinit(self):
        srv = FakeMaxLeanServer(lambda name, args, hdrs: {'status': 'ok', 'error_count': 0}, sse=True, expire_once=True)
        client = maxlean_mcp.MaxLeanClient(
            url='https://example.invalid/mcp', api_key='mxl_secret', user='审计台', transport=srv,
        )
        res = client.check(code='import Mathlib\n')
        self.assertEqual(res['status'], 'ok')
        self.assertEqual(srv.init_count, 2)   # 初次初始化 + 404 后自动重建
        last_url, last_hdrs, _ = srv.calls[-1]
        self.assertEqual(last_hdrs['Authorization'], 'Bearer mxl_secret')
        self.assertNotIn('X-MaxLean-User', last_hdrs)   # 非 ASCII 用户名走 query 参数
        self.assertIn('user=%E5%AE%A1%E8%AE%A1%E5%8F%B0', last_url)
        self.assertEqual(last_hdrs['Mcp-Session-Id'], 'mcp-sid-2')

    def test_401_trips_breaker_and_records_auth_error(self):
        def fail_401(url, raw, hdrs, timeout):
            raise _http_err(401, 'invalid api key')

        client = maxlean_mcp.MaxLeanClient(url='https://example.invalid/mcp', api_key='mxl_bad', transport=fail_401)
        with self.assertRaises(maxlean_mcp.MaxLeanAuthError):
            client.check(code='import Mathlib\n')
        self.assertFalse(client.is_available())
        self.assertIn('HTTP 401', client.auth_error())
        self.assertNotIn('mxl_bad', client.auth_error())

    def test_429_cools_down_without_blocking(self):
        def fail_429(url, raw, hdrs, timeout):
            raise _http_err(429, 'rate limited', headers={'Retry-After': '30'})

        client = maxlean_mcp.MaxLeanClient(url='https://example.invalid/mcp', api_key='mxl_ok', transport=fail_429)
        with self.assertRaises(maxlean_mcp.MaxLeanRateLimitError):
            client.search(query='sq_nonneg')
        self.assertFalse(client.is_available())
        # 冷却期内立刻跳过，不会睡死 30s
        with self.assertRaises(maxlean_mcp.MaxLeanRateLimitError):
            client.search(query='sq_nonneg', max_wait=0.1)

    def test_transport_error_only_for_initial_direct_network_failure(self):
        def request(*responses, url=maxlean_mcp.DEFAULT_MCP_URL):
            send = mock.Mock(side_effect=responses)
            c = maxlean_mcp.MaxLeanClient(url=url, api_key='', transport=send)
            with mock.patch.object(maxlean_mcp.time, 'sleep'):
                c.check(code='import Mathlib', strict_ci=True)

        for failure in (ConnectionResetError(), urllib.error.URLError(TimeoutError())):
            with self.assertRaises(maxlean_mcp.MaxLeanTransportError):
                request(failure)
        for replies in [(_http_err(401),), (_http_err(429),), (ValueError('invalid payload'),),
                        (_http_err(503, headers={'Retry-After': '1'}), ConnectionResetError()),
                        (maxlean_mcp._PostDeadline(),)]:
            with self.assertRaises(maxlean_mcp.MaxLeanError) as caught:
                request(*replies)
            self.assertNotIsInstance(caught.exception, maxlean_mcp.MaxLeanTransportError)
        with self.assertRaises(maxlean_mcp.MaxLeanError) as handshake:
            request(ConnectionResetError(), url='https://example.invalid/mcp')
        self.assertNotIsInstance(handshake.exception, maxlean_mcp.MaxLeanTransportError)

    def test_public_connect_budget_ends_before_the_lean_request(self):
        # 经过真实 urllib 和 http.client，只把 TCP/TLS 换成内存中的套接字。
        c = maxlean_mcp.MaxLeanClient(url=maxlean_mcp.DEFAULT_MCP_URL, api_key='')
        for timeout in (65.0, 3.0):
            sock = mock.Mock()
            body = _mcp_tool_resp({'status': 'ok'}, req_id=1).encode()
            sock.makefile.return_value = io.BytesIO(b'HTTP/1.1 200 OK\r\n\r\n' + body)
            seen = []

            def connect(conn):
                seen.append(conn.timeout)
                conn.sock = sock

            with mock.patch('urllib.request.getproxies', return_value={}), \
                    mock.patch.object(http.client.HTTPSConnection, 'connect', connect):
                payload = {'id': 1, 'method': 'tools/call'}
                reply, _, _ = c._raw_post(payload, timeout=timeout, phase='direct')
            self.assertEqual(reply, 'reply')
            self.assertEqual(seen, [min(timeout, 10.0)])
            sock.settimeout.assert_called_once_with(timeout)
            self.assertTrue(sock.sendall.called)
        self.assertEqual(c.stats()['mcp_post_direct_reply'], 2)

    def test_public_connect_timeout_is_counted_once_without_resending(self):
        c = maxlean_mcp.MaxLeanClient(url=maxlean_mcp.DEFAULT_MCP_URL, api_key='', timeout=65)
        with mock.patch('urllib.request.getproxies', return_value={}), \
                mock.patch.object(http.client.HTTPSConnection, 'connect',
                                  side_effect=TimeoutError('private endpoint')) as connect:
            for _ in range(3):
                with self.assertRaises(maxlean_mcp.MaxLeanError):
                    c.call_tool('lean_try')
            self.assertEqual(connect.call_count, 3)
        self.assertTrue(c.public_network_backoff())
        self.assertEqual(c.stats()['mcp_connect_timeout'], 3)
        self.assertEqual(c.stats()['mcp_post_direct_timeout'], 3)
        self.assertEqual(c.stats()['mcp_post'], 3)
        self.assertNotIn('private endpoint', str(c.stats()))

    def test_short_connect_budget_excludes_sessions_and_custom_endpoints(self):
        default = maxlean_mcp.DEFAULT_MCP_URL
        for url, key, phase in [(default, '', 'init'), (default, '', 'session'),
                                (default, 'test', 'direct'), ('https://example.org/mcp', '', 'direct')]:
            c = maxlean_mcp.MaxLeanClient(url=url, api_key=key)
            with mock.patch('urllib.request.getproxies', return_value={}), \
                    mock.patch.object(http.client.HTTPSConnection, 'connect', autospec=True,
                                      side_effect=TimeoutError()) as connect:
                with self.assertRaises(urllib.error.URLError):
                    c._raw_post({}, timeout=45.0, phase=phase)
            self.assertEqual(connect.call_args.args[0].timeout, 45.0)
            self.assertNotIn('mcp_connect_timeout', c.stats())

    def test_public_startup_timeouts_back_off_once_per_burst_then_recover(self):
        server = FakeMaxLeanServer(lambda *_: {'status': 'ok'})
        send = mock.Mock(side_effect=urllib.error.URLError(TimeoutError('connect')))
        c = maxlean_mcp.MaxLeanClient(url=maxlean_mcp.DEFAULT_MCP_URL, api_key='', transport=send)
        with mock.patch.object(maxlean_mcp.time, 'time', return_value=1000.) as now:
            for _ in range(2):
                with self.assertRaises(maxlean_mcp.MaxLeanError):
                    c.call_tool('lean_try')
                self.assertTrue(c.is_available())
            for wait in (120, 240, 480, 480):
                with self.assertRaisesRegex(maxlean_mcp.MaxLeanError, '超时'):
                    c.call_tool('lean_try')
                self.assertFalse(c.is_available())
                # 已在途的另一条超时，不能把等待期翻倍。
                c._startup_result('direct', 'timeout', False)
                with self.assertRaises(maxlean_mcp.MaxLeanRateLimitError) as err:
                    c.call_tool('lean_check', max_wait=0)
                self.assertEqual(err.exception.skip, 'cooldown')
                now.return_value += wait - 1
                self.assertFalse(c.is_available())
                now.return_value += 1
                self.assertTrue(c.is_available())
            self.assertEqual(send.call_count, 6)
            self.assertEqual(c.stats()['mcp_post_direct_timeout'], 6)
            self.assertEqual(c.stats()['mcp_rpc_skip_cooldown'], 4)
            send.side_effect = server
            self.assertEqual(c.call_tool('lean_check')['status'], 'ok')
            send.side_effect = TimeoutError()
            for _ in range(3):
                with self.assertRaises(maxlean_mcp.MaxLeanError):
                    c.call_tool('lean_try')
            self.assertTrue(c.is_available())

    def test_connection_failures_and_timeouts_share_public_startup_backoff(self):
        send = mock.Mock(side_effect=[ConnectionResetError(), TimeoutError(), urllib.error.URLError('EOF')])
        c = maxlean_mcp.MaxLeanClient(url=maxlean_mcp.DEFAULT_MCP_URL, api_key='', transport=send)
        self.assertFalse(c.public_network_backoff())
        for i in range(3):
            with self.assertRaises(maxlean_mcp.MaxLeanError):
                c.call_tool('lean_try')
            self.assertEqual(c.public_network_backoff(), i == 2)
        self.assertEqual(c.stats()['mcp_post_direct_transport'], 2)
        self.assertEqual(c.stats()['mcp_post_direct_timeout'], 1)
        with self.assertRaises(maxlean_mcp.MaxLeanRateLimitError):
            c.call_tool('lean_verify', max_wait=0)
        self.assertEqual(send.call_count, 3)
        c._startup_result('direct', 'reply', True)
        self.assertTrue(c.is_available())
        self.assertFalse(c.public_network_backoff())
        # 已收到过服务端响应，之后的短暂断流不能再触发启动保护。
        for _ in range(3):
            c._startup_result('direct', 'transport', False)
        self.assertFalse(c.public_network_backoff())
        c.reset()
        self.assertFalse(c.public_network_backoff())

    def test_http_errors_never_permit_new_offline_projects(self):
        for code in (401, 403, 429, 503):
            with self.subTest(code=code):
                send = mock.Mock(return_value=(code, {}, ''))
                c = maxlean_mcp.MaxLeanClient(url=maxlean_mcp.DEFAULT_MCP_URL, api_key='', transport=send)
                with mock.patch.object(maxlean_mcp.time, 'sleep'), self.assertRaises(maxlean_mcp.MaxLeanError):
                    c.call_tool('lean_try')
                for _ in range(3):
                    c._startup_result('direct', 'transport', False)
                self.assertFalse(c.public_network_backoff())

    def test_startup_backoff_rechecks_waiters_before_sending(self):
        send = mock.Mock()
        c = maxlean_mcp.MaxLeanClient(url=maxlean_mcp.DEFAULT_MCP_URL, api_key='',
                                       transport=send, concurrency=1)
        acquire = c._sem.acquire

        def delayed(**kwargs):
            for _ in range(3):
                c._startup_result('direct', 'timeout', False)
            return acquire(**kwargs)

        with mock.patch.object(c._sem, 'acquire', side_effect=delayed):
            with self.assertRaises(maxlean_mcp.MaxLeanRateLimitError) as err:
                c.call_tool('lean_try')
        self.assertEqual(err.exception.skip, 'cooldown')
        send.assert_not_called()
        self.assertTrue(c._sem.acquire(blocking=False))
        c._sem.release()

    def test_public_late_reply_clears_only_startup_backoff(self):
        c = maxlean_mcp.MaxLeanClient(url=maxlean_mcp.DEFAULT_MCP_URL, api_key='',
                                       transport=mock.Mock(side_effect=TimeoutError()))
        for _ in range(3):
            with self.assertRaises(maxlean_mcp.MaxLeanError):
                c.call_tool('lean_search')
        self.assertFalse(c.is_available())
        c._startup_result('direct', 'reply', True)
        self.assertTrue(c.is_available())
        c.reset()
        for _ in range(3):
            c._startup_result('direct', 'timeout', False)
        self.assertFalse(c.is_available())
        with self.assertRaises(maxlean_mcp.MaxLeanRateLimitError):
            c._handle_http_error(_http_err(429, 'slow down'))
        c._startup_result('direct', 'reply', True)
        self.assertFalse(c.is_available())

    def test_startup_backoff_excludes_deadlines_private_sessions_and_body_timeouts(self):
        c = maxlean_mcp.MaxLeanClient(url=maxlean_mcp.DEFAULT_MCP_URL, api_key='')
        for _ in range(3):
            with self.assertRaises(TimeoutError):
                c._raw_post({}, phase='direct', deadline=1)
            c._startup_result('init', 'timeout', False)
        self.assertTrue(c.is_available())
        resp = mock.MagicMock()
        resp.__enter__.return_value.read.side_effect = TimeoutError()
        with mock.patch.object(c, '_opener') as op:
            op.return_value.open.return_value = resp
            for _ in range(3):
                with self.assertRaises(maxlean_mcp.MaxLeanError):
                    c.call_tool('lean_check')
            self.assertEqual(c.stats()['mcp_post_direct_timeout'], 3)
            self.assertTrue(c.is_available())
            self.assertNotIn('mcp_connect_timeout', c.stats())
        private = maxlean_mcp.MaxLeanClient(url=maxlean_mcp.DEFAULT_MCP_URL, api_key='test')
        for _ in range(3):
            private._startup_result('direct', 'timeout', False)
        self.assertTrue(private.is_available())

    def test_public_inline_preserves_identity_rate_limits_and_workspace_sessions(self):
        server = FakeMaxLeanServer(lambda name, args, headers: {'status': 'ok'}, sse=True)
        c = maxlean_mcp.MaxLeanClient(url=maxlean_mcp.DEFAULT_MCP_URL, api_key='', user='desk-ai',
                                       transport=server, concurrency=2, rpm=10)
        for name in ('lean_check', 'lean_try', 'lean_search', 'lean_verify'):
            self.assertEqual(c.call_tool(name, {})['status'], 'ok')
        self.assertEqual(server.init_count, 0)
        self.assertEqual(len(server.calls), 4)
        for _, headers, req in server.calls:
            self.assertEqual(headers['X-MaxLean-User'], 'desk-ai')
            self.assertNotIn('Mcp-Session-Id', headers)
            self.assertEqual(req['method'], 'tools/call')
        c.check(session_id='ws', file='Main.lean')
        self.assertEqual(server.init_count, 1)
        self.assertEqual(server.calls[-1][1]['Mcp-Session-Id'], 'mcp-sid-1')
        c.check(code='import Mathlib')
        self.assertNotIn('Mcp-Session-Id', server.calls[-1][1])
        c.search(goal_id='goal')
        self.assertEqual(server.init_count, 1)
        self.assertEqual(server.calls[-1][1]['Mcp-Session-Id'], 'mcp-sid-1')

    def test_session_limit_stops_reopening_but_respects_cooldown_for_all(self):
        seen = []
        def send(url, raw, headers, timeout):
            req = json.loads(raw)
            seen.append(req['method'])
            if req['method'] == 'initialize':
                raise _http_err(429, 'sub_principal_limit_exceeded', {'Retry-After': '120'})
            return 200, {}, _mcp_tool_resp({'status': 'ok'}, req_id=req['id'])
        c = maxlean_mcp.MaxLeanClient(url=maxlean_mcp.DEFAULT_MCP_URL, api_key='', transport=send)
        with mock.patch.object(maxlean_mcp.time, 'time', return_value=1000):
            with self.assertRaises(maxlean_mcp.MaxLeanRateLimitError):
                c.workspace_open({'Main.lean': 'import Mathlib'})
        with mock.patch.object(maxlean_mcp.time, 'time', return_value=1090):
            with self.assertRaises(maxlean_mcp.MaxLeanRateLimitError):
                c.check(code='import Mathlib', max_wait=0)
        with mock.patch.object(maxlean_mcp.time, 'time', return_value=1130):
            self.assertEqual(c.check(code='import Mathlib')['status'], 'ok')
            with self.assertRaises(maxlean_mcp.MaxLeanRateLimitError):
                c.workspace_open({'Main.lean': 'import Mathlib'})
        self.assertEqual(seen, ['initialize', 'tools/call'])
        c.reset()
        with self.assertRaises(maxlean_mcp.MaxLeanRateLimitError):
            c.workspace_open({'Main.lean': 'import Mathlib'})
        self.assertEqual(seen[-1], 'initialize')

    def test_private_endpoint_keeps_handshake(self):
        for url, key in ((maxlean_mcp.DEFAULT_MCP_URL, 'test-only'), ('http://localhost:8888/mcp', '')):
            server = FakeMaxLeanServer(lambda *a: {'status': 'ok'})
            c = maxlean_mcp.MaxLeanClient(url=url, api_key=key, transport=server)
            c.check(code='import Mathlib')
            self.assertEqual(server.init_count, 1)
            self.assertEqual(server.calls[-1][1]['Mcp-Session-Id'], 'mcp-sid-1')

    def test_public_single_shard_lanes_share_fair_budget(self):
        with mock.patch.dict(os.environ, {'MAXLEAN_ENABLED': '1'}, clear=True):
            maxlean_mcp.configure_shard('fast')
            self.assertEqual(maxlean_mcp.default_client().concurrency, 1)
            maxlean_mcp.configure_shard('slow')
            self.assertEqual(maxlean_mcp.default_client().concurrency, 3)
            os.environ['MAXLEAN_CONCURRENCY'] = '2'
            maxlean_mcp.configure_shard('fast')
            self.assertEqual(maxlean_mcp.default_client().concurrency, 2)

    def test_configure_shard_isolates_user_and_caps_budget(self):
        with mock.patch.dict(os.environ, {'MAXLEAN_API_KEY': 'mxl_key', 'MAXLEAN_USER': 'desk-ai'}, clear=True):
            maxlean_mcp.configure_shard(lane='slow', shard=3, shards=8)
            c = maxlean_mcp.default_client()
            self.assertEqual(c.user, 'desk-ai-s3')
            self.assertEqual(c.concurrency, 1)
            self.assertLessEqual(c.rpm * 8, 120)

    def test_persistent_workspace_session_reuses_sid_and_closes_once(self):
        files = {}
        actions = []

        def handler(name, args, hdrs):
            if name == 'lean_workspace':
                act = args['action']
                actions.append(act)
                if act == 'open':
                    files['Main.lean'] = args['files']['Main.lean']
                    return {'session_id': 'sess_1'}
                if act == 'read':
                    return {'content': files['Main.lean']}
                if act == 'close':
                    return {'closed': True}
            if name == 'lean_check':
                self.assertEqual(args['session_id'], 'sess_1')
                files['Main.lean'] = files['Main.lean'].replace('sorry', 'trivial')
                return {'status': 'ok', 'error_count': 0, 'sorry_count': 0, 'autopilot_applied': True}
            return {}

        srv = FakeMaxLeanServer(handler)
        client = maxlean_mcp.MaxLeanClient(url='https://example.invalid/mcp', api_key='mxl_k', transport=srv)
        init_src = 'import Mathlib\n\nnamespace Sub.S1\n\ntheorem solution : True := by\n  sorry\n\nend Sub.S1\n'
        with client.session({'Main.lean': init_src}) as sess:
            r = sess.replace_namespace_block('Sub.S1', 'theorem solution : True := by\n  sorry', autopilot=True)
            self.assertTrue(r['autopilot_applied'])
            self.assertIn('trivial', sess.text)
        self.assertEqual(actions, ['open', 'read', 'close'])


class TestAiDeskMaxLeanIntegration(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.orig_lean = lean_check.LEAN
        lean_check.LEAN = Path(self.tmp.name) / 'lean'
        (lean_check.LEAN / 'Audit').mkdir(parents=True, exist_ok=True)
        ai_desk.CALLS.clear()
        ai_desk.reset_providers()

    def tearDown(self):
        lean_check.LEAN = self.orig_lean
        maxlean_mcp.reset()
        ai_desk.CALLS.clear()
        self.tmp.cleanup()

    def _patch_client(self, handler, env_extra=None):
        srv = FakeMaxLeanServer(handler)
        client = maxlean_mcp.MaxLeanClient(url='https://example.invalid/mcp', api_key='mxl_test', transport=srv)
        env = {'MAXLEAN_API_KEY': 'mxl_test', 'MAXLEAN_USER': 'desk-ai'}
        if env_extra:
            env.update(env_extra)
        return srv, client, mock.patch.dict(os.environ, env, clear=False), mock.patch.object(maxlean_mcp, 'default_client', return_value=client)

    def _write_audit(self, mod, body):
        p = lean_check.module_path(mod)
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(f'import Mathlib\n\n{lean_check.HEADER}\nnamespace {mod}\n\n{body}\n\nend {mod}\n', encoding='utf-8')

    def test_screen_uses_maxlean_api_card_when_local_mathlib_absent(self):
        def handler(name, args, hdrs):
            self.assertEqual(name, 'lean_search')
            if args.get('mode') == 'api_card':
                out = []
                for q in args['queries']:
                    if q == 'Nat.Prime':
                        out.append({'query': q, 'found': True, 'name': 'Nat.Prime'})
                    elif q == 'MeasureTheory':
                        # 真实服务对命名空间返回 resolved_from=fuzzy_fallback 且 name 以 MeasureTheory. 开头
                        out.append({'query': q, 'found': True, 'name': 'MeasureTheory.llr', 'resolved_from': 'fuzzy_fallback'})
                    else:
                        # 真实服务对不存在名字也会返回 found=True + fuzzy_fallback 到不相关符号，必须识破并拒绝！
                        out.append({'query': q, 'found': True, 'name': 'Lean.ConstantKind.thm', 'resolved_from': 'fuzzy_fallback'})
                return {'batch': out}
            return {'batch': [{'query': q, 'hits': []} for q in args.get('queries') or []]}

        _, _, env_p, cli_p = self._patch_client(handler)
        with env_p, cli_p, mock.patch.object(ai_desk, 'mathlib_names', return_value=None):
            ok_reply = json.dumps({'formalisable': True, 'mathlib': ['Nat.Prime', 'MeasureTheory'], 'claim': '素数定理', 'why': '可写'})
            r1 = ai_desk.screen({'id': '2501.00001', 'title': 'T', 'abstract': 'A'}, ask=lambda _: f'```json\n{ok_reply}\n```')
            self.assertTrue(r1['ok'])

            bad_reply = json.dumps({'formalisable': True, 'mathlib': ['Nat.Prime', 'TotallyFake.Thm'], 'claim': '假定理', 'why': '可写'})
            r2 = ai_desk.screen({'id': '2501.00002', 'title': 'T', 'abstract': 'A'}, ask=lambda _: f'```json\n{bad_reply}\n```')
            self.assertFalse(r2['ok'])
            self.assertIn('TotallyFake.Thm', r2['why'])

    def test_review_prompt_appends_statement_lint_hints(self):
        self._write_audit('Audit.A10', 'def claim_1 : Prop := ∀ x : ℝ, x ^ (1/2 : ℝ) ≥ 0')
        s = {
            'forms': {'A10': {'id': 'A10', 'paper': '2501.00001', 'version': 'v1', 'skipped': []}},
            'claims': {'A10.claim_1': {'id': 'A10.claim_1', 'form': 'A10', 'label': 'Theorem 1'}},
        }

        def handler(name, args, hdrs):
            self.assertEqual(name, 'lean_check')
            self.assertTrue(args.get('audit_ci_lint'))
            return {'status': 'ok', 'statement_lint': [{'code': 'rpow_unconstrained_base', 'line': 5, 'message': 'Real.rpow base not constrained >= 0'}]}

        _, _, env_p, cli_p = self._patch_client(handler)
        with env_p, cli_p:
            prompt = ai_desk.review_prompt(
                s['forms']['A10'], [s['claims']['A10.claim_1']],
                fetch=lambda _: b'\\begin{theorem} x^{1/2} \\ge 0 \\end{theorem}', s=s,
            )
            self.assertIn('rpow_unconstrained_base', prompt)
            self.assertIn('verify against the paper', prompt)

    def test_public_equiv_checks_candidate_locally_without_opening_workspace(self):
        self._write_audit('Audit.A10', 'def claim_1 : Prop := True')
        self._write_audit('Audit.A10s1', 'def claim_1 : Prop := True')
        s = {'claims': {'A10.claim_1': {'id': 'A10.claim_1', 'form': 'A10'}},
             'forms': {'A10': {'id': 'A10', 'at': '2026-12-10T00:00:00Z'}}}
        server = FakeMaxLeanServer(lambda *args: {'status': 'solved', 'proof_script': 'constructor <;> intro h <;> exact h'})
        client = maxlean_mcp.MaxLeanClient(url=maxlean_mcp.DEFAULT_MCP_URL, api_key='', transport=server)
        local = mock.Mock(return_value={'ok': True})
        with mock.patch.object(maxlean_mcp, 'available', return_value=True), \
                mock.patch.object(maxlean_mcp, 'default_client', return_value=client), \
                mock.patch.object(ai_desk, '_try_auto_equiv', return_value=None):
            r = ai_desk._run_equiv(s, 'A10.claim_1', 'A10s1', [self.fail], '', local, auto_equiv=True)
        self.assertTrue(r['ok'] and r['mcp'])
        self.assertEqual([req['params']['name'] for _, _, req in server.calls], ['lean_try'])
        local.assert_called_once()
        self.assertIn('constructor', local.call_args.args[2])

    def _public_unsolved(self, ask, check, *, auto=True, attempts=1, server=None):
        self._write_audit('Audit.A10', 'def claim_1 : Prop := True')
        self._write_audit('Audit.A10s1', 'def claim_1 : Prop := True')
        s = {'claims': {'A10.claim_1': {'id': 'A10.claim_1', 'form': 'A10', 'paper': 'fixture'}},
             'forms': {'A10': {'id': 'A10', 'version': 'v1', 'at': '2026-12-10T00:00:00Z'},
                       'A10s1': {'id': 'A10s1'}}}
        server = server or FakeMaxLeanServer(lambda *args: {'status': 'failed', 'solved': False})
        client = maxlean_mcp.MaxLeanClient(url=maxlean_mcp.DEFAULT_MCP_URL, api_key='', transport=server)
        with mock.patch.object(maxlean_mcp, 'available', side_effect=client.is_available), \
                mock.patch.object(maxlean_mcp, 'default_client', return_value=client), \
                mock.patch.object(ai_desk, 'llm_equiv', return_value=True), \
                mock.patch.object(ai_desk, '_try_auto_equiv', return_value=None):
            result = ai_desk._run_equiv(s, 'A10.claim_1', 'A10s1', [ask], '', check,
                                        auto_equiv=auto, attempts=attempts)
        return result, client.stats()

    def test_named_proof_gets_diagnostics_without_allocating_another_maxlean_session(self):
        def ask(prompt):
            prompts.append(prompt)
            self.assertTrue(ai_desk.pirten.permitted())
            return '```lean\nimport Mathlib\ntheorem solution : True := by trivial\n```'

        for auto in (True, False):
            prompts = []
            check = mock.Mock(side_effect=[dict(ok=False, errors=['diagnostic A10']),
                                           dict(ok=True, errors=[])])
            with self.subTest(auto=auto), ai_desk.pirten.coding_batch(), mock.patch.dict(
                    os.environ, PIRTEN_API_KEY='test-only', PIRTEN_PROJECT='equiv:fixture:v1',
                    PIRTEN_LEAN_TOOLS='1'):
                result, stats = self._public_unsolved(ask, check, auto=auto, attempts=2)
                self.assertTrue(result['ok'], result)
                self.assertEqual(check.call_count, 2)
                self.assertIn('diagnostic A10', prompts[1])
                self.assertEqual(stats.get('mcp_post', 0), int(auto))
                self.assertEqual(stats.get('mcp_post_direct_reply', 0), int(auto))

    def test_no_workspace_when_inline_misses_and_model_is_unavailable(self):
        for auto in (True, False):
            with self.subTest(auto=auto):
                ask = mock.Mock(side_effect=RuntimeError('没有可用的模型渠道'))
                result, stats = self._public_unsolved(ask, self.fail, auto=auto)
                self.assertFalse(result['ok'])
                self.assertIn('没有可用的模型渠道', result['errors'][0])
                self.assertEqual(stats.get('mcp_post_direct_reply', 0), int(auto))
                self.assertEqual(stats.get('mcp_post', 0), int(auto))
                ask.assert_called_once()

    def test_no_workspace_for_missing_code_accepted_proof_or_local_fault(self):
        for reply, verdict in [('no code', None),
                               ('```lean\nexample : True := by trivial\n```', {'ok': True}),
                               ('```lean\nexample : True := by trivial\n```', {'ok': False, 'fault': True})]:
            with self.subTest(reply=reply, verdict=verdict):
                check = mock.Mock(return_value=verdict)
                result, stats = self._public_unsolved(lambda _: reply, check)
                self.assertEqual(check.call_count, int(verdict is not None))
                self.assertEqual(result['ok'], bool(verdict and verdict.get('ok')))
                self.assertEqual(stats.get('mcp_post_direct_reply'), 1)
                self.assertEqual(stats['mcp_post'], 1)

    def test_open_on_first_repair_only_and_close_once(self):
        order = []

        def handler(name, args, headers):
            order.append(args.get('action', name))
            if name == 'lean_workspace':
                return {'session_id': 'session'} if args['action'] == 'open' else {'closed': True}
            return {'solved': False}

        def check(*args):
            order.append('check')
            return {'ok': False, 'errors': ['type mismatch']}

        ask = lambda _: '```lean\nexample : False := by trivial\n```'
        with mock.patch.object(ai_desk, '_mcp_heal_and_diagnose_solution', return_value=(False, None, [])) as heal:
            result, stats = self._public_unsolved(ask, check, attempts=2, server=FakeMaxLeanServer(handler))
        self.assertFalse(result['ok'])
        self.assertEqual(order, ['lean_try', 'check', 'open', 'check', 'close'])
        self.assertEqual(heal.call_count, 2)
        self.assertEqual(stats['mcp_post_init_reply'], 1)

    def test_failed_workspace_open_is_not_repeated_on_later_repair(self):
        ask = lambda _: '```lean\nexample : False := by trivial\n```'
        with mock.patch.object(ai_desk, '_open_mcp_solution_session', return_value=(None, ())) as opening:
            result, stats = self._public_unsolved(ask, lambda *a: {'ok': False, 'errors': ['bad']}, attempts=2)
        self.assertFalse(result['ok'])
        self.assertEqual(result['attempts'], 2)
        opening.assert_called_once()
        self.assertEqual(stats['mcp_post'], 1)

    def test_equiv_zero_llm_solved_by_maxlean_and_checked_by_guard(self):
        self._write_audit('Audit.A10', 'def claim_1 : Prop := True')
        self._write_audit('Audit.A10s1', 'def claim_1 : Prop := True')
        s = {'claims': {'A10.claim_1': {'id': 'A10.claim_1', 'form': 'A10'}},
             'forms': {'A10': {'id': 'A10', 'at': '2026-12-10T00:00:00Z'}}}
        closed = []

        def handler(name, args, hdrs):
            if name == 'lean_workspace':
                if args['action'] == 'open':
                    return {'session_id': 'sess_eq'}
                if args['action'] == 'close':
                    closed.append(args['session_id'])
                    return {'closed': True}
            if name == 'lean_try':
                self.assertEqual(args['mode'], 'solve')
                return {'status': 'solved', 'solved': True, 'tactic': 'constructor <;> intro h <;> exact h'}
            return {}

        llm_called = []
        checked = []

        def fake_check_sol(n, goal, src, mods):
            checked.append(src)
            if 'constructor <;> intro h <;> exact h' in src:
                return dict(ok=True, fault=False, errors=[], axioms=[])
            return dict(ok=False, fault=False, errors=['local auto_equiv failed'])

        _, _, env_p, cli_p = self._patch_client(handler)
        with env_p, cli_p:
            res = ai_desk._run_equiv(
                s, 'A10.claim_1', 'A10s1', [lambda p: (llm_called.append(p), '')[1]],
                '', fake_check_sol, auto_equiv=True,
            )
        self.assertTrue(res['ok'])
        self.assertTrue(res.get('mcp'))
        self.assertEqual(llm_called, [])
        self.assertEqual(ai_desk.CALLS.get('mcp_equiv'), 1)
        self.assertEqual(closed, ['sess_eq'])
        self.assertIn('constructor <;> intro h <;> exact h', res['source'])

    def test_equiv_rejects_forbidden_maxlean_tactic_and_heals_llm_attempt(self):
        self._write_audit('Audit.A10', 'def claim_1 : Prop := True')
        self._write_audit('Audit.A10s1', 'def claim_1 : Prop := True')
        s = {'claims': {'A10.claim_1': {'id': 'A10.claim_1', 'form': 'A10'}},
             'forms': {'A10': {'id': 'A10', 'at': '2026-12-10T00:00:00Z'}}}
        ws_files = {}

        def handler(name, args, hdrs):
            if name == 'lean_workspace':
                act = args['action']
                if act == 'open':
                    ws_files['Main.lean'] = args['files']['Main.lean']
                    return {'session_id': 'sess_heal'}
                if act == 'read':
                    return {'content': ws_files['Main.lean']}
                if act == 'close':
                    return {'closed': True}
            if name == 'lean_try':
                # 零 LLM 返回带禁用词 native_decide 的 tactic，必须被 guard 拦下
                return {'status': 'solved', 'solved': True, 'tactic': 'native_decide'}
            if name == 'lean_check':
                # LLM 稿件报错后，autopilot 自动修好成 constructor <;> trivial
                ws_files['Main.lean'] = (
                    ws_files['Main.lean'].split('namespace Sub.S10s1')[0]
                    + 'namespace Sub.S10s1\n\ntheorem solution : Audit.A10.claim_1 ↔ Audit.A10s1.claim_1 := by\n'
                    + '  constructor <;> trivial\n\nend Sub.S10s1\n'
                )
                return {'status': 'ok', 'error_count': 0, 'sorry_count': 0, 'autopilot_applied': True}
            return {}

        def fake_check_sol(n, goal, src, mods):
            if 'constructor <;> trivial' in src:
                return dict(ok=True, fault=False, errors=[], axioms=[])
            return dict(ok=False, fault=False, errors=["unknown identifier 'bad_lemma'"])

        asks_seen = []

        def fake_ask(p):
            asks_seen.append(p)
            return '```lean\nimport Mathlib\nimport Audit.A10\nimport Audit.A10s1\ntheorem solution : Audit.A10.claim_1 ↔ Audit.A10s1.claim_1 := by\n  exact bad_lemma\n```'

        _, _, env_p, cli_p = self._patch_client(handler)
        with env_p, cli_p:
            res = ai_desk._run_equiv(s, 'A10.claim_1', 'A10s1', [fake_ask], '', fake_check_sol, auto_equiv=True)
        self.assertTrue(res['ok'])
        self.assertEqual(len(asks_seen), 1)   # 一次 LLM + autopilot 自愈，省掉二次 LLM
        self.assertEqual(ai_desk.CALLS.get('mcp_heal'), 1)
        self.assertIn('constructor <;> trivial', res['source'])

    def test_equiv_disprove_triggers_early_differ(self):
        self._write_audit('Audit.A10', 'def claim_1 : Prop := ∀ n : ℕ, n ≥ 0')
        self._write_audit('Audit.A10s1', 'def claim_1 : Prop := ∀ n : ℕ, n > 0')
        s = {'claims': {'A10.claim_1': {'id': 'A10.claim_1', 'form': 'A10'}},
             'forms': {'A10': {'id': 'A10', 'at': '2026-12-10T00:00:00Z'}}}

        def handler(name, args, hdrs):
            if name == 'lean_workspace':
                return {'session_id': 'sess_dis'} if args['action'] == 'open' else {'closed': True}
            if name == 'lean_try':
                return {'status': 'disproved', 'disproved': True, 'counterexample': {'n': 0}}
            return {}

        seen_hints = []

        def fake_unequal(ma, cname, mb, a, b, ask=None, hint=''):
            seen_hints.append(hint)
            return 'A10 uses n ≥ 0 while A10s1 uses strict n > 0 (fails at n = 0)'

        llm_called = []
        _, _, env_p, cli_p = self._patch_client(handler)
        with env_p, cli_p, mock.patch.object(ai_desk, '_check_clearly_unequal', side_effect=fake_unequal):
            res = ai_desk._run_equiv(
                s, 'A10.claim_1', 'A10s1', [lambda p: (llm_called.append(p), '')[1]],
                '', lambda *a, **kw: dict(ok=False, fault=False, errors=['fail']),
                auto_equiv=True, early_stop=True,
            )
        self.assertFalse(res['ok'])
        self.assertTrue(res.get('early_differ'))
        self.assertEqual(llm_called, [])
        self.assertTrue(seen_hints and '0' in seen_hints[0])

    def test_equiv_batch_uses_maxlean_oneshot_and_search_hints(self):
        self._write_audit('Audit.A10', 'def claim_1 : Prop := True\ndef claim_2 : Prop := True')
        self._write_audit('Audit.A10s1', 'def claim_1 : Prop := True')
        self._write_audit('Audit.A10s2', 'def claim_1 : Prop := True')
        s = {
            'claims': {
                'A10.claim_1': {'id': 'A10.claim_1', 'form': 'A10'},
                'A10.claim_2': {'id': 'A10.claim_2', 'form': 'A10'},
            },
            'forms': {'A10': {'id': 'A10', 'at': '2026-12-10T00:00:00Z'}},
        }

        def handler(name, args, hdrs):
            if name == 'lean_try':
                if 'claim_1' in args.get('code', '') and 'A10s1' in args.get('code', ''):
                    return {'status': 'solved', 'solved': True, 'tactic': 'exact Iff.rfl'}
                return {'status': 'failed', 'solved': False}
            if name == 'lean_search':
                return {'batch': [{'query': 'Bad.lem', 'found': False, 'nearest': [{'name': 'Good.lem', 'sig': 'True ↔ True'}]}]}
            return {}

        prompts = []

        def fake_ask(p):
            prompts.append(p)
            if len(prompts) == 1:
                return '```lean item_1\nimport Mathlib\nimport Audit.A10\nimport Audit.A10s2\ntheorem solution : Audit.A10.claim_2 ↔ Audit.A10s2.claim_1 := by\n  exact Bad.lem\n```'
            return '```lean item_1\nimport Mathlib\nimport Audit.A10\nimport Audit.A10s2\ntheorem solution : Audit.A10.claim_2 ↔ Audit.A10s2.claim_1 := by\n  exact Good.lem\n```'

        def fake_check_sol(n, goal, src, mods):
            if 'set_option maxHeartbeats 30000' in src:
                return dict(ok=False, fault=False, errors=['local auto skipped'])
            if 'exact Iff.rfl' in src or 'exact Good.lem' in src:
                return dict(ok=True, fault=False, errors=[], axioms=[])
            return dict(ok=False, fault=False, errors=["unknown identifier 'Bad.lem'"])

        def fake_check_batch(items):
            if all(fake_check_sol(*it)['ok'] for it in items):
                return dict(ok=True, fault=False, errors=[])
            return dict(ok=False, fault=False, errors=["unknown identifier 'Bad.lem'"])

        _, _, env_p, cli_p = self._patch_client(handler)
        with env_p, cli_p:
            solved = ai_desk._run_equiv_batch(
                s, [('A10.claim_1', 'A10s1', ''), ('A10.claim_2', 'A10s2', '')],
                [fake_ask], check_sol_batch=fake_check_batch, check_sol=fake_check_sol, auto_equiv=True,
            )
        self.assertEqual(set(solved.keys()), {'A10.claim_1', 'A10.claim_2'})
        self.assertTrue(solved['A10.claim_1'].get('mcp'))
        self.assertEqual(len(prompts), 2)
        self.assertIn('Good.lem', prompts[1])

    def test_equiv_enriches_retry_feedback_with_goals_and_mathlib_search(self):
        self._write_audit('Audit.A10', 'def claim_1 : Prop := True')
        self._write_audit('Audit.A10s1', 'def claim_1 : Prop := True')
        s = {'claims': {'A10.claim_1': {'id': 'A10.claim_1', 'form': 'A10'}},
             'forms': {'A10': {'id': 'A10', 'at': '2026-12-10T00:00:00Z'}}}

        def handler(name, args, hdrs):
            if name == 'lean_workspace':
                return {'session_id': 'sess_fb'} if args['action'] == 'open' else {'closed': True}
            if name == 'lean_check':
                return {
                    'status': 'error', 'error_count': 1, 'sorry_count': 0,
                    'errors': [{'line': 12, 'col': 3, 'kind': 'unknown_ident', 'message': "unknown identifier 'Real.exp_plus'", 'fix_hint': 'Check Real.exp_add'}],
                    'goals': [{'goal_id': 'g_1', 'decl': 'solution', 'line': 12, 'hyps': ['x : ℝ'], 'target': 'Audit.A10.claim_1 ↔ Audit.A10s1.claim_1'}],
                }
            if name == 'lean_try':
                return {'status': 'failed', 'solved': False}
            if name == 'lean_search':
                return {'batch': [{'query': 'Real.exp_plus', 'found': False, 'nearest': [{'name': 'Real.exp_add', 'sig': 'Real.exp (x + y) = Real.exp x * Real.exp y'}]}]}
            return {}

        prompts = []

        def fake_ask(p):
            prompts.append(p)
            if len(prompts) == 1:
                return '```lean\nimport Mathlib\nimport Audit.A10\nimport Audit.A10s1\ntheorem solution : Audit.A10.claim_1 ↔ Audit.A10s1.claim_1 := by\n  exact Real.exp_plus\n```'
            return '```lean\nimport Mathlib\nimport Audit.A10\nimport Audit.A10s1\ntheorem solution : Audit.A10.claim_1 ↔ Audit.A10s1.claim_1 := by\n  exact Iff.rfl\n```'

        def fake_check_sol(n, goal, src, mods):
            if 'exact Iff.rfl' in src:
                return dict(ok=True, fault=False, errors=[], axioms=[])
            return dict(ok=False, fault=False, errors=["unknown identifier 'Real.exp_plus'"])

        _, _, env_p, cli_p = self._patch_client(handler)
        with env_p, cli_p:
            res = ai_desk._run_equiv(s, 'A10.claim_1', 'A10s1', [fake_ask], '', fake_check_sol, auto_equiv=False)
        self.assertTrue(res['ok'])
        self.assertEqual(len(prompts), 2)
        self.assertIn('Real.exp_add', prompts[1])
        self.assertIn('Current open Lean tactic goals', prompts[1])

    def test_hunt_zero_llm_disprove_and_refute(self):
        self._write_audit('Audit.A10', 'def claim_1 : Prop := ∀ n : ℕ, n > 0')
        s = {
            'forms': {'A10': {'id': 'A10', 'paper': '2501.00001', 'version': 'v1'}},
            'claims': {'A10.claim_1': {'id': 'A10.claim_1', 'form': 'A10', 'paper': '2501.00001', 'label': 'Lemma 1'}},
        }

        def handler(name, args, hdrs):
            if name == 'lean_workspace':
                return {'session_id': 'sess_hunt'} if args['action'] == 'open' else {'closed': True}
            if name == 'lean_try' and args.get('mode') == 'disprove':
                return {'status': 'counterexample_found', 'summary': 'COUNTEREXAMPLE FOUND: n := 0', 'witnesses': ['n := 0']}
            if name == 'lean_check':
                return {'status': 'ok', 'error_count': 0, 'sorry_count': 1}
            if name == 'lean_try' and args.get('mode') == 'solve':
                return {'status': 'solved', 'committed': True, 'proof_script': 'intro h\nhave := h 0\nomega'}
            return {}

        llm_called = []
        _, _, env_p, cli_p = self._patch_client(handler)
        with env_p, cli_p:
            res = ai_desk.hunt(
                s, 'A10.claim_1',
                fetch=lambda _: b'\\begin{lemma} n > 0 \\end{lemma}',
                ask=lambda p: (llm_called.append(p), '')[1],
                check_sol=lambda n, goal, src, mods: dict(ok=True, fault=False, errors=[], axioms=[]),
            )
        self.assertTrue(res['ok'])
        self.assertEqual(res['attempts'], 0)
        self.assertEqual(llm_called, [])
        self.assertEqual(ai_desk.CALLS.get('mcp_hunt'), 1)
        self.assertIn('omega', res['source'])
        self.assertIn('MaxLean disprove', res['search'])

    def test_hunt_disprove_hint_injected_into_llm_prompt(self):
        self._write_audit('Audit.A10', 'def claim_1 : Prop := ∀ n : ℕ, n > 0')
        s = {
            'forms': {'A10': {'id': 'A10', 'paper': '2501.00001', 'version': 'v1'}},
            'claims': {'A10.claim_1': {'id': 'A10.claim_1', 'form': 'A10', 'paper': '2501.00001', 'label': 'Lemma 1'}},
        }

        def handler(name, args, hdrs):
            if name == 'lean_workspace':
                return {'session_id': 'sess_hunt2'} if args['action'] == 'open' else {'closed': True}
            if name == 'lean_try' and args.get('mode') == 'disprove':
                return {'status': 'disproved', 'disproved': True, 'counterexample': 'n = 0'}
            if name == 'lean_check':
                return {'status': 'ok', 'error_count': 0, 'sorry_count': 1}
            if name == 'lean_try' and args.get('mode') == 'solve':
                return {'status': 'failed', 'solved': False}
            return {}

        prompts = []

        def fake_ask(p):
            prompts.append(p)
            return '```lean\nimport Mathlib\nimport Audit.A10\ntheorem solution : ¬ Audit.A10.claim_1 := by\n  intro h; have := h 0; omega\n```'

        _, _, env_p, cli_p = self._patch_client(handler)
        with env_p, cli_p:
            res = ai_desk.hunt(
                s, 'A10.claim_1',
                fetch=lambda _: b'\\begin{lemma} n > 0 \\end{lemma}',
                ask=fake_ask,
                check_sol=lambda n, goal, src, mods: dict(ok=True, fault=False, errors=[], axioms=[]),
            )
        self.assertTrue(res['ok'])
        self.assertTrue(prompts and 'n = 0' in prompts[0])

    def test_second_autopilot_heals_failed_formalisation(self):
        self._write_audit('Audit.A10', 'def claim_1 : Prop := True')
        s = {
            'forms': {'A10': {'id': 'A10', 'paper': '2501.00001', 'version': 'v1'}},
            'claims': {'A10.claim_1': {'id': 'A10.claim_1', 'form': 'A10', 'paper': '2501.00001', 'label': 'Thm 1', 'original': 'True'}},
        }
        ws = {}
        closed = []

        def handler(name, args, hdrs):
            if name == 'lean_workspace':
                act = args['action']
                if act == 'open':
                    ws['Main.lean'] = args['files']['Main.lean']
                    return {'session_id': 'sess_sec'}
                if act == 'read':
                    return {'content': ws['Main.lean']}
                if act == 'close':
                    closed.append(args['session_id'])
                    return {'closed': True}
            if name == 'lean_check':
                ws['Main.lean'] = f'import Mathlib\n\n{lean_check.HEADER}\n\nnoncomputable def claim_1 : Prop := True\n'
                return {'status': 'ok', 'error_count': 0, 'sorry_count': 0, 'autopilot_applied': True}
            return {}

        def fake_check(n, src, claims):
            if 'noncomputable def claim_1' in src:
                return dict(ok=True, fault=False, errors=[])
            return dict(ok=False, fault=False, errors=['failed to compile definition, consider marking it as noncomputable'])

        ask_calls = []

        def fake_ask(p):
            ask_calls.append(p)
            if 'Prove they are equivalent' in p:
                return '```lean\nimport Mathlib\nimport Audit.A10\nimport Audit.A10s1\ntheorem solution : Audit.A10.claim_1 ↔ Audit.A10s1.claim_1 := by\n  exact Iff.rfl\n```'
            return '```lean\nimport Mathlib\ndef claim_1 : Prop := True\n```\n```json\n{"original": "True"}\n```'

        _, _, env_p, cli_p = self._patch_client(handler)
        with env_p, cli_p:
            res = ai_desk.second(
                s, 'A10.claim_1',
                fetch=lambda _: b'\\begin{theorem} True \\end{theorem}',
                ask=fake_ask,
                check=fake_check,
                check_sol=lambda n, goal, src, mods: dict(ok=True, fault=False, errors=[]),
            )
        self.assertTrue(res['ok'])
        self.assertIn('noncomputable def claim_1', res['source'])
        self.assertEqual(ai_desk.CALLS.get('mcp_heal'), 1)
        self.assertIn('sess_sec', closed)

    def test_sweep_merges_mcp_calls_and_auth_errors(self):
        import ci, lean_desk  # noqa: PLC0415

        orig_data = ci.DATA
        ci.DATA = Path(self.tmp.name) / 'data'
        ci.DATA.mkdir(parents=True, exist_ok=True)
        try:
            ci.save('lean.json', {'forms': {}, 'claims': {}})
            ci.save('proposals.json', [{'id': '2501.00001', 'title': 'T', 'abstract': 'A', 'status': 'pending', 'issue': 1, 'user': 'u1'}])

            def fail_401(url, raw, hdrs, timeout):
                raise _http_err(401, 'bad maxlean key')

            client = maxlean_mcp.MaxLeanClient(url='https://example.invalid/mcp', api_key='mxl_bad', transport=fail_401)
            ok_json = json.dumps({'formalisable': True, 'mathlib': ['Nat.Prime'], 'claim': '素数定理', 'why': '可写'})
            with mock.patch.dict(os.environ, {'MAXLEAN_API_KEY': 'mxl_bad'}, clear=False), \
                 mock.patch.object(maxlean_mcp, 'default_client', return_value=client), \
                 mock.patch.object(ai_desk, 'mathlib_names', return_value=None):
                out_dir = Path(self.tmp.name) / 'out'
                res = ai_desk.sweep(out_dir, ask=lambda _: f'```json\n{ok_json}\n```', lane='fast')
            self.assertIn('maxlean', res.get('auth_errors') or {})
            self.assertIn('HTTP 401', res['auth_errors']['maxlean'])
            self.assertGreaterEqual(res['calls'].get('mcp_failed', 0), 1)
            # 无本地索引且远程核验也失败，不把未经核对的名称当作通过或拒绝。
            self.assertEqual(len(res['results']), 1)
            self.assertNotIn('ok', res['results'][0])
            self.assertIn('Mathlib 索引不可用', res['results'][0]['error'])
            # 本地索引可用时，MaxLean 的 401 不阻塞初筛。
            with mock.patch.object(ai_desk, 'mathlib_names', return_value={'Nat.Prime'}), \
                 mock.patch.object(maxlean_mcp, 'default_client', return_value=client):
                recovered = ai_desk.sweep(out_dir, ask=lambda _: ok_json, lane='fast')
            self.assertTrue(recovered['results'][0]['ok'])
        finally:
            ci.DATA = orig_data


class TestLeanCheckMaxLeanBackend(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.orig_lean = lean_check.LEAN
        lean_check.LEAN = Path(self.tmp.name) / 'lean'
        (lean_check.LEAN / 'Audit').mkdir(parents=True, exist_ok=True)

    def tearDown(self):
        lean_check.LEAN = self.orig_lean
        maxlean_mcp.reset()
        self.tmp.cleanup()

    def test_check_formalisation_and_solution_via_maxlean_backend(self):
        seen_codes = []

        def handler(name, args, hdrs):
            if name == 'lean_check':
                self.assertTrue(args['code'].startswith(seen_codes[-1]))
                self.assertNotIn('checkNonVacuousEquiv', seen_codes[-1])
                seen_codes.append(args['code'])
                return dict(status='ok', error_count=0, sorry_count=0, errors=[],
                            info_messages=[dict(message=args['code'].split('Lean.logInfo "')[-1].split('"')[0])])
            self.assertEqual(name, 'lean_verify')
            self.assertEqual(args['mode'], 'certify')
            self.assertFalse(args['allow_native_decide'])
            seen_codes.append(args['code'])
            return {'status': 'VERIFIED', 'error_count': 0, 'sorry_count': 0, 'axioms': ['propext', 'Classical.choice']}

        srv = FakeMaxLeanServer(handler)
        client = maxlean_mcp.MaxLeanClient(url='https://example.invalid/mcp', api_key='mxl_k', transport=srv)
        env = {'LEAN_BACKEND': 'maxlean', 'MAXLEAN_API_KEY': 'mxl_k', 'LEAN_LSP': '1'}
        with mock.patch.dict(os.environ, env, clear=False), mock.patch.object(maxlean_mcp, 'default_client', return_value=client):
            self.assertTrue(lean_check._mcp_checker_enabled())
            self.assertFalse(lean_check._lsp_enabled())

            # 1. guard 仍优先拦截非法代码，不发远端请求
            bad = lean_check.check_formalisation('10', 'import Mathlib\ndef claim_1 : Prop := by sorry\n', ['claim_1'])
            self.assertFalse(bad['ok'])
            self.assertEqual(seen_codes, [])

            # 2. 合法形式化通过云端 lean_verify 并写盘
            r_form = lean_check.check_formalisation('10', 'import Mathlib\ndef claim_1 : Prop := True\n', ['claim_1'])
            self.assertTrue(r_form['ok'])
            self.assertTrue(lean_check.module_path('Audit.A10').exists())
            self.assertIn('#check (Audit.A10.claim_1 : Prop)', seen_codes[-1])

            # 3. 证明校验自动内联 Audit.A10 并用 _desk_goal_check 核对目标类型
            sol_src = 'import Mathlib\nimport Audit.A10\ntheorem solution : Audit.A10.claim_1 := by trivial\n'
            r_sol = lean_check.check_solution('10', 'Audit.A10.claim_1', sol_src, ['Audit.A10'])
            self.assertTrue(r_sol['ok'])
            self.assertEqual(r_sol['axioms'], ['propext', 'Classical.choice'])
            self.assertIn('_desk_goal_check', seen_codes[-1])

            # 4. 批量形式化与批量证明校验均支持 MaxLean 后端，且等价目标注入非空洞等价内核检查
            r_fb = lean_check.check_formalisations_batch([
                ('10s1', 'import Mathlib\ndef claim_1 : Prop := True\n', ['claim_1']),
                ('10s2', 'import Mathlib\ndef claim_1 : Prop := True\n', ['claim_1']),
            ])
            self.assertTrue(r_fb['ok'])
            self.assertIn('#check (Audit.A10s1.claim_1 : Prop)', seen_codes[-1])
            self.assertIn('#check (Audit.A10s2.claim_1 : Prop)', seen_codes[-1])
            self.assertTrue(lean_check.module_path('Audit.A10s1').exists())
            r_sb = lean_check.check_solutions_batch([
                ('10s1', 'Audit.A10.claim_1 ↔ Audit.A10s1.claim_1',
                 'import Mathlib\nimport Audit.A10\nimport Audit.A10s1\ntheorem solution : Audit.A10.claim_1 ↔ Audit.A10s1.claim_1 := Iff.rfl\n',
                 ['Audit.A10', 'Audit.A10s1']),
            ])
            self.assertTrue(r_sb['ok'])
            self.assertIn('10s1', r_sb['items'])
            self.assertIn('checkNonVacuousEquiv', seen_codes[-1])

            # 5. 等价静态预检仍在远端编译前拦截引用原模块 refute_claim_1 的空洞证明
            before_n = len(seen_codes)
            r_leak = lean_check.check_solution(
                '10s1', 'Audit.A10.claim_1 ↔ Audit.A10s1.claim_1',
                'import Mathlib\nimport Audit.A10\nimport Audit.A10s1\ntheorem solution : Audit.A10.claim_1 ↔ Audit.A10s1.claim_1 := by have := Audit.A10.refute_claim_1; exact Iff.rfl\n',
                ['Audit.A10', 'Audit.A10s1'],
            )
            self.assertFalse(r_leak['ok'])
            self.assertEqual(len(seen_codes), before_n)

    def test_plain_verification_needs_the_current_source_receipt(self):
        client = mock.Mock()
        client.verify.return_value = dict(status='VERIFIED', axioms=['propext'])
        markers = []
        sent = []
        def respond(**kwargs):
            source = client.verify.call_args.kwargs['code']
            self.assertTrue(kwargs['code'].startswith(source))
            self.assertEqual(kwargs['deadline'], 42)
            self.assertIn('\nsection DeskSrc', source)
            self.assertNotIn('checkNonVacuousEquiv', kwargs['code'])
            sent.append(source)
            markers.append(kwargs['code'].split('Lean.logInfo "')[-1].split('"')[0])
            return dict(status='ok', error_count=0, errors=[], sorry_count=0,
                        info_messages=[dict(message=markers[0])])
        client.check.side_effect = respond
        before = 'import Mathlib.Data.Nat.Basic\nimport Mathlib.Tactic\ndef n := 1\n'
        after = before.replace(':= 1', ':= 2')
        with mock.patch.object(maxlean_mcp, 'default_client', return_value=client):
            self.assertTrue(lean_check._mcp_verify_code(before, deadline=42)[0])
            ok, errors, fault, axioms = lean_check._mcp_verify_code(after, deadline=42)
            self.assertFalse(ok)
            self.assertTrue(fault)
            self.assertEqual(axioms, [])
            self.assertIn('源码', errors[0])
            self.assertTrue(sent[0].startswith('import Mathlib.Data.Nat.Basic\nimport Mathlib.Tactic\nsection DeskSrc'))
            self.assertNotEqual(markers[0], markers[1])
            self.assertNotEqual(sent[0].splitlines()[2], sent[1].splitlines()[2])
            self.assertEqual((client.verify.call_count, client.check.call_count), (2, 2))

    def test_corrupt_or_contradictory_certification_never_starts_a_check(self):
        client = mock.Mock()
        timeout = 'Lean compilation timed out during verification:\ntimed out after 55093ms'
        with mock.patch.object(maxlean_mcp, 'default_client', return_value=client):
            for row in [
                {}, dict(status='VERIFIED'), dict(status='VERIFIED', axioms={'thm': 'bad'}),
                dict(status='VERIFIED', axioms=[], custom_axioms='bad'),
                dict(status='VERIFIED', axioms=[], errors=['compiler error']),
                dict(status='VERIFIED', axioms=[], error_count='invalid'),
                dict(status='VERIFIED', axioms=[], sorry_count=-1),
                dict(status='VERIFIED', axioms=[], error_count=False),
                dict(status='INVALID', reason=timeout),
            ]:
                with self.subTest(row=row):
                    client.verify.return_value = row
                    ok, errors, fault, used = lean_check._mcp_verify_code('import Mathlib')
                    self.assertEqual((ok, bool(errors), fault, used), (False, True, True, []))
            client.verify.return_value = dict(status='INVALID', reason=timeout, error_count=1,
                                              errors=[dict(message='unknown identifier')])
            ok, errors, fault, used = lean_check._mcp_verify_code('import Mathlib')
            self.assertEqual((ok, fault), (False, False))
            self.assertIn('unknown identifier', errors[0])
            client.check.assert_not_called()

    def test_stale_receipt_does_not_write_a_formalisation(self):
        client = mock.Mock()
        client.verify.return_value = dict(status='VERIFIED', axioms=[])
        client.check.return_value = dict(status='ok', error_count=0, sorry_count=0,
                                         info_messages=[dict(message='DESK_SOURCE_DONE_earlier')])
        with mock.patch.object(lean_check, '_mcp_checker_enabled', return_value=True), \
                mock.patch.object(maxlean_mcp, 'default_client', return_value=client):
            result = lean_check.check_formalisation('17', 'import Mathlib\ndef claim_1 : Prop := True\n', ['claim_1'])
        self.assertFalse(result['ok'])
        self.assertTrue(result['fault'])
        self.assertFalse(lean_check.module_path('Audit.A17').exists())

    def test_strict_proof_and_nonvacuity_receipts_are_both_required(self):
        client = mock.Mock()
        client.verify.return_value = dict(status='VERIFIED', axioms=['propext'])
        meta = dict(status='ok', error_count=0, sorry_count=0, errors=[])
        markers = []
        def receipt(**kwargs):
            text = kwargs['code']
            self.assertIn('\n  Lean.logInfo "', text)
            tag = text.split('Lean.logInfo "')[-1].split('"')[0]
            markers.append(tag)
            return dict(dict(meta, info_messages=[dict(message=tag)]), **extra)
        target = [('Sub.S27s1', 'Sub.S27s1.solution')]
        with mock.patch.object(maxlean_mcp, 'default_client', return_value=client):
            for extra, expected_ok, expected_fault in [
                ({}, True, False), (dict(info_messages=[]), False, True),
                (dict(status='timeout'), False, True), (dict(sorry_count=1), False, True),
                (dict(error_count=False), False, True), (dict(errors={'message': 'bad'}), False, True),
                (dict(info_messages=None), False, True), (dict(sorry_count=None), False, True),
                (dict(error_count=1, errors=[dict(message='空洞等价（未使用前提）')]), False, False),
            ]:
                client.check.side_effect = receipt
                result = lean_check._mcp_verify_code('import Mathlib', equiv_targets=target, deadline=42)
                self.assertEqual((result[0], result[2]), (expected_ok, expected_fault))
                self.assertEqual(client.verify.call_args.kwargs['deadline'], 42)
                self.assertEqual(client.check.call_args.kwargs['deadline'], 42)
                self.assertIn(lean_check.EQUIV_AUDIT_DONE, client.check.call_args.kwargs['code'])
            first = client.check.call_args.kwargs['code'].splitlines()[1]
            self.assertTrue(first.startswith('section DeskEq'))
            extra = dict(info_messages=[dict(message=markers[0])])
            stale = lean_check._mcp_verify_code('import Mathlib\n-- new proof', equiv_targets=target)
            self.assertFalse(stale[0])
            self.assertTrue(stale[2])
            self.assertNotEqual(first, client.check.call_args.kwargs['code'].splitlines()[1])
            self.assertNotEqual(markers[0], markers[-1])
            client.check.reset_mock()
            client.verify.return_value = dict(status='INVALID', error_count=1)
            self.assertFalse(lean_check._mcp_verify_code('import Mathlib\n-- invalid', equiv_targets=target)[0])
            client.check.assert_not_called()

    def test_only_compiler_recursion_from_the_frozen_pair_can_request_fallback(self):
        prefix = 'Verification rejected (unsafe_decl): Unsafe or partial declaration rejected in certify mode: '
        client = mock.Mock()
        with mock.patch.object(maxlean_mcp, 'default_client', return_value=client):
            for name, extra, fault in [
                ('Audit.A2567.repCount2204._unsafe_rec', {}, True),
                ('Audit.A2567s7.Nested.recFn._unsafe_rec', {}, True),
                ('Audit.A2567s8.repCount2204._unsafe_rec', {}, False),
                ('Sub.S2567s7.myFn._unsafe_rec', {}, False),
                ('Audit.A2567.repCount2204', {}, False),
                ('Audit.A2567.fn._unsafe_rec', {'error_count': 1}, False),
                ('Audit.A2567.fn._unsafe_rec', {'sorry_count': 1}, False),
                ('Audit.A2567.fn._unsafe_rec', {'custom_axioms': ['bad']}, False),
            ]:
                client.verify.return_value = dict(status='INVALID', reason=prefix + name, **extra)
                with self.subTest(name=name, extra=extra):
                    ok, errors, retry, _ = lean_check._mcp_verify_code(
                        'import Mathlib', frozen_modules=['Audit.A2567', 'Audit.A2567s7'])
                    self.assertFalse(ok)
                    self.assertTrue(errors)
                    self.assertEqual(retry, fault)
                    self.assertFalse(lean_check._mcp_verify_code('import Mathlib')[2])
        client.check.assert_not_called()

    def test_compiler_ctor_index_needs_the_enum_in_the_frozen_input(self):
        prefix = 'Verification rejected (unsafe_decl): Unsafe or partial declaration rejected in certify mode: '
        enum = 'inductive Point\n  | a | b | c\n  deriving DecidableEq\n'
        pair = ['Audit.A12', 'Audit.A12s3']
        name = 'Audit.A12.Point.ctorIdx._impl'
        client = mock.Mock()
        path = lean_check.module_path(pair[0])
        with mock.patch.object(maxlean_mcp, 'default_client', return_value=client):
            for source, code, rejected, extra, fault in [
                (enum, enum, name, {}, True),
                (enum, enum, name, {'errors': ['bad goal']}, False),
                (enum, enum, name, {'error_count': 1}, False),
                (enum, enum, name, {'sorry_count': 1}, False),
                (enum, enum, name, {'custom_axioms': ['bad']}, False),
                (enum, enum, name, {'status': 'ERROR'}, False),
                (enum, enum, 'Sub.S12s3.Point.ctorIdx._impl', {}, False),
                (enum, enum, 'Audit.A13.Point.ctorIdx._impl', {}, False),
                (enum, enum, 'Audit.A12.Other.ctorIdx._impl', {}, False),
                (enum, enum, 'Audit.A12.Point._impl', {}, False),
                (enum, enum, name + '.another', {}, False),
                (enum, '', name, {}, False),
                (enum, 'end Audit.A12\nnamespace Sub.S12s3\n' + enum, name, {}, False),
                (enum, enum + 'partial def f := f', name, {}, False),
                ('/-\n' + enum + '-/', enum, name, {}, False),
                ('unsafe ' + enum, enum, name, {}, False),
                (enum + 'unsafe def Point.ctorIdx._impl := 1', enum, name, {}, False),
                (None, enum, name, {}, False),
            ]:
                with self.subTest(source=source, code=code, rejected=rejected, extra=extra):
                    if source is None:
                        path.unlink(missing_ok=True)
                    else:
                        path.write_text(lean_check.wrap(pair[0], ['Mathlib'], source), encoding='utf-8')
                    client.verify.return_value = {'status': 'INVALID', 'reason': prefix + rejected, **extra}
                    full = lean_check.wrap(pair[0], ['Mathlib'], code)
                    ok, errors, retry, used = lean_check._mcp_verify_code(full, frozen_modules=pair)
                    self.assertFalse(ok)
                    self.assertTrue(errors)
                    self.assertEqual(retry, fault)
                    self.assertEqual(used, [])
                    self.assertFalse(lean_check._mcp_verify_code(full)[2])
            lean_check.module_path(pair[1]).write_text(lean_check.wrap(pair[1], ['Mathlib'], enum), encoding='utf-8')
            client.verify.return_value = dict(status='INVALID', reason=prefix + 'Audit.A12s3.Point.ctorIdx._impl')
            result = lean_check._mcp_verify_code(lean_check.wrap(pair[1], ['Mathlib'], enum), frozen_modules=pair)
            self.assertTrue(result[2])
            self.assertFalse(result[0])
        client.check.assert_not_called()

    def test_maxlean_backend_rejects_custom_axioms_and_marks_fault_on_network_error(self):
        def bad_axiom_handler(name, args, hdrs):
            return {'status': 'VERIFIED', 'error_count': 0, 'sorry_count': 0, 'axioms': ['propext', 'Lean.ofReduceBool']}

        srv = FakeMaxLeanServer(bad_axiom_handler)
        client = maxlean_mcp.MaxLeanClient(url='https://example.invalid/mcp', api_key='mxl_k', transport=srv)
        env = {'LEAN_BACKEND': 'maxlean', 'MAXLEAN_API_KEY': 'mxl_k'}
        with mock.patch.dict(os.environ, env, clear=False), mock.patch.object(maxlean_mcp, 'default_client', return_value=client):
            r = lean_check.check_formalisation('11', 'import Mathlib\ndef claim_1 : Prop := True\n', ['claim_1'])
            self.assertFalse(r['ok'])
            self.assertFalse(r['fault'])
            self.assertTrue(any('公理' in e for e in r['errors']))

        def net_err(url, raw, hdrs, timeout):
            raise OSError('connection refused')

        client_err = maxlean_mcp.MaxLeanClient(url='https://example.invalid/mcp', api_key='mxl_k', transport=net_err)
        with mock.patch.dict(os.environ, env, clear=False), mock.patch.object(maxlean_mcp, 'default_client', return_value=client_err):
            r2 = lean_check.check_formalisation('12', 'import Mathlib\ndef claim_1 : Prop := True\n', ['claim_1'])
            self.assertFalse(r2['ok'])
            self.assertTrue(r2['fault'])


class BacklogAndStuckFixesTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.lean_dir = Path(self.tmp.name) / 'lean'
        (self.lean_dir / 'Audit').mkdir(parents=True)
        (self.lean_dir / 'Sub').mkdir(parents=True)
        self.p_lean = mock.patch.object(lean_check, 'LEAN', self.lean_dir)
        self.p_lean.start()
        ai_desk.CALLS.clear()
        ai_desk.reset_providers()

    def tearDown(self):
        self.p_lean.stop()
        self.tmp.cleanup()

    def test_extract_error_identifiers_handles_typeclass_and_structure_fields(self):
        errs = [
            'failed to synthesize instance of type class\n  Finite (HalfEdge n D)\n\nHint: ...',
            "`neg_mem'` is not a field of structure `Submodule`",
            'Unknown constant `PiTensorProduct.tmul`',
        ]
        idents, insts = maxlean_mcp.extract_error_identifiers(errs)
        self.assertIn('Submodule', idents)
        self.assertIn('PiTensorProduct.tmul', idents)
        self.assertEqual(insts, ['Finite (HalfEdge n D)'])

    def test_compact_lean_for_prompt_folds_huge_hex_tables(self):
        big_list = ', '.join(f'0x{i:064x}' for i in range(4500))
        src = (
            'import Mathlib\nnamespace Audit.A2581\n'
            f'def blocks21Part0 : List ℕ := [{big_list}]\n'
            'def claim_21 : Prop := blocks21Part0.length > 0\n'
            'end Audit.A2581\n'
        )
        self.assertGreater(len(src), 250_000)
        compact = ai_desk._compact_lean_for_prompt(src)
        self.assertLess(len(compact), 5_000)
        self.assertIn('def blocks21Part0 : List ℕ := [', compact)
        self.assertIn('literal data omitted', compact)
        self.assertIn('def claim_21 : Prop := blocks21Part0.length > 0', compact)

    def test_revive_stale_rescues_input_length_and_mcp_gen2_without_looping(self):
        s = {
            'forms': {
                'A2581': {
                    'id': 'A2581', 'paper': '1605.00723', 'version': 'v1', 'user': 'alice',
                    'at': '2026-12-10T00:00:00Z', 'issue': 2581,
                    'ai_review': {
                        'tries': 3, 'revived': 1, 'escalate': True,
                        'error': 'HTTP 400 peer: {"error":{"message":"Range of input length should be [1, 1048576]"}}',
                    },
                },
                'A2823': {
                    'id': 'A2823', 'paper': '2501.00001', 'version': 'v1', 'user': 'bob',
                    'at': '2026-12-10T00:00:00Z', 'issue': 2823,
                },
            },
            'claims': {
                'A2581.claim_1': {
                    'id': 'A2581.claim_1', 'form': 'A2581', 'paper': '1605.00723',
                    'label': 'Theorem 1', 'status': 'pending', 'user': 'alice', 'reviews': [],
                },
                'A2823.claim_1': {
                    'id': 'A2823.claim_1', 'form': 'A2823', 'paper': '2501.00001',
                    'label': 'Theorem 1', 'status': 'refuted', 'user': 'bob',
                    'result': {'kind': 'refute', 'issue': 2824, 'user': 'bob', 'module': 'Sub.S2824', 'name': 'solution'},
                    'ai_second': {'tries': 3, 'revived': 1, 'escalate': True, 'errors': ['Unknown identifier `Basis`']},
                },
            },
        }
        # 未开 MaxLean：只复活 A2581（超长输入），不复活 revived=1 的 second
        c1 = lean_desk.revive_stale(s, limit=3, mcp_enabled=False)
        self.assertEqual(c1.get('review'), 1)
        self.assertNotIn('second', c1)
        self.assertEqual(s['forms']['A2581']['ai_review']['tries'], 0)
        self.assertEqual(s['forms']['A2581']['ai_review']['revived'], 2)

        # 再次调用不会无限复活 A2581
        s['forms']['A2581']['ai_review']['tries'] = 3
        s['forms']['A2581']['ai_review']['error'] = 'HTTP 400 peer: Range of input length should be [1, 1048576]'
        c2 = lean_desk.revive_stale(s, limit=3, mcp_enabled=True)
        self.assertNotIn('review', c2)
        # 开启 MaxLean：revived=1 的存量 second 获 1 次 gen-2 抢救
        self.assertEqual(c2.get('second'), 1)
        self.assertEqual(s['claims']['A2823.claim_1']['ai_second']['tries'], 2)
        self.assertEqual(s['claims']['A2823.claim_1']['ai_second']['revived'], 2)

        # 试满后再次调用也不再循环复活
        s['claims']['A2823.claim_1']['ai_second']['tries'] = 3
        c3 = lean_desk.revive_stale(s, limit=3, mcp_enabled=True)
        self.assertEqual(c3, {})

    def test_recompute_retry_unblocks_stuck_judge_and_publishes(self):
        (self.lean_dir / 'Audit' / 'A2710.lean').write_text(
            'import Mathlib\nnamespace Audit.A2710\ndef claim_12 : Prop := 1 = 2\nend Audit.A2710\n', encoding='utf-8'
        )
        (self.lean_dir / 'Sub' / 'S2711.lean').write_text(
            'import Mathlib\nimport Audit.A2710\nnamespace Sub.S2711\ntheorem solution : ¬ Audit.A2710.claim_12 := by decide\nend Sub.S2711\n',
            encoding='utf-8',
        )
        s = {
            'forms': {
                'A2710': {'id': 'A2710', 'paper': '2501.02710', 'version': 'v1', 'user': 'alice', 'issue': 2710, 'at': '2026-12-10T00:00:00Z'},
                'A2710s12': {'id': 'A2710s12', 'paper': '2501.02710', 'version': 'v1', 'user': 'desk-ai', 'second_of': 'A2710.claim_12'},
            },
            'claims': {
                'A2710.claim_12': {
                    'id': 'A2710.claim_12', 'form': 'A2710', 'paper': '2501.02710',
                    'label': 'Theorem 12', 'status': 'refuted', 'user': 'alice', 'severity': '轻微',
                    'result': {'kind': 'refute', 'issue': 2711, 'user': 'alice', 'module': 'Sub.S2711', 'name': 'solution', 'at': '2026-12-10T01:00:00Z'},
                    'equiv': [{'other': 'A2710s12.claim_1', 'module': 'Sub.S2710s12', 'user': 'desk-ai'}],
                    'judge': {
                        'severity': '轻微', 'agree': True, 'scale': 3, 'passed': False,
                        'version': {'latest': 'v1', 'ok': True},
                        'recompute': {'ok': False, 'output': "TypeError: unsupported operand type(s) for /: 'Laurent' and 'Laurent'"},
                    },
                },
                'A2710s12.claim_1': {
                    'id': 'A2710s12.claim_1', 'form': 'A2710s12', 'paper': '2501.02710',
                    'label': 'Theorem 12', 'status': 'frozen', 'user': 'desk-ai',
                },
            },
        }
        self.assertTrue(lean_desk.needs_recompute_retry(s['claims']['A2710.claim_12']))
        self.assertEqual([c['id'] for c in lean_desk.recompute_todo(s)], ['A2710.claim_12'])
        self.assertIn('A2710.claim_12', [c['id'] for c in ai_desk.todo(s)[2]])
        self.assertEqual(lean_desk._ai_backlog(s)['judge'], 1)

        prompts = []
        def fake_ask(p):
            prompts.append(p)
            return '```python\nprint("CONFIRMED")\n```\n```json\n{"fact": "按论文定义，在 n=1 时为 1 != 2"}\n```'

        res = ai_desk.judge(
            s, 'A2710.claim_12',
            fetch=lambda url: b'\\documentclass{article}\\begin{document}Theorem 12: 1=2\\end{document}',
            ask=fake_ask,
            run=lambda code: (0, 'CONFIRMED\n'),
        )
        self.assertTrue(res.get('recompute_only'))
        self.assertEqual(len(prompts), 1)   # 跳过定性与版本核对，只重跑 Python 重算
        self.assertIn("TypeError: unsupported operand type(s)", prompts[0])

        notes = lean_desk.apply_ai(s, res, write=False)
        j = s['claims']['A2710.claim_12']['judge']
        self.assertTrue(j['passed'])
        self.assertTrue(j['recompute']['ok'])
        self.assertIn('publish_at', j)
        self.assertEqual(s['claims']['A2710.claim_12']['recompute_tries'], 1)
        self.assertEqual(len(notes), 1)
        self.assertIn('重算重试通过了自动关卡', notes[0][1])
        self.assertEqual(lean_desk.recompute_todo(s), [])

    def test_mcp_zero_llm_equiv_works_for_peer_second_without_calling_llm(self):
        (self.lean_dir / 'Audit' / 'A9001.lean').write_text(
            'import Mathlib\nnamespace Audit.A9001\ndef claim_1 : Prop := ∀ n : ℕ, n + 0 = n\nend Audit.A9001\n',
            encoding='utf-8',
        )
        (self.lean_dir / 'Audit' / 'A9001s1.lean').write_text(
            'import Mathlib\nnamespace Audit.A9001s1\ndef claim_1 : Prop := ∀ n : ℕ, n + 0 = n\nend Audit.A9001s1\n',
            encoding='utf-8',
        )
        s = {
            'forms': {
                'A9001': {'id': 'A9001', 'paper': '2601.09001', 'version': 'v1', 'user': 'alice', 'at': '2026-12-16T01:00:00Z'},
                'A9001s1': {'id': 'A9001s1', 'paper': '2601.09001', 'version': 'v1', 'user': 'bob', 'second_of': 'A9001.claim_1'},
            },
            'claims': {
                'A9001.claim_1': {'id': 'A9001.claim_1', 'form': 'A9001', 'paper': '2601.09001', 'label': 'Thm 1', 'status': 'pending'},
            },
        }
        # 确保是参与者交的第二版（not llm_equiv）
        self.assertFalse(ai_desk.llm_equiv(s, 'A9001.claim_1'))

        def handler(name, args, hdrs):
            if name == 'lean_try' and args.get('mode') == 'solve':
                return {'status': 'solved', 'proof_script': 'rfl'}
            return {'status': 'ok'}

        def fake_check_sol(n, goal, src, mods):
            # 让本机 _try_auto_equiv 未通过，验证 MaxLean 确定性 solve 接管并闭合参与者第二版等价
            if 'set_option maxHeartbeats 30000' in src:
                return {'ok': False, 'errors': ['local auto skipped']}
            return {'ok': 'rfl' in src}

        srv = FakeMaxLeanServer(handler)
        client = maxlean_mcp.MaxLeanClient(url='https://example.invalid/mcp', api_key='mxl_k', transport=srv)
        llm_called = []
        with mock.patch.object(maxlean_mcp, 'default_client', return_value=client), \
             mock.patch.object(maxlean_mcp, 'available', return_value=True):
            res = ai_desk._run_equiv(
                s, 'A9001.claim_1', 'A9001s1', [lambda p: llm_called.append(p) or ''],
                '', check_sol=fake_check_sol, auto_equiv=True,
            )
        self.assertTrue(res['ok'])
        self.assertTrue(res.get('mcp'))
        self.assertEqual(llm_called, [])


if __name__ == '__main__':
    unittest.main()
