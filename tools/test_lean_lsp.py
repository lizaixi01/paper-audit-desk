"""常驻 Lean 池的预热、断流恢复和工具时限。只用受控进程替身。"""
import queue
import threading
import unittest
from unittest.mock import Mock, patch

import lean_check as lc


class LeanPoolTests(unittest.TestCase):
    READY = (True, [], 'Real.sqrt (x : ℝ) : ℝ', False)
    TIMEOUT = (False, ['LSP 检查超时'], '', True)

    def setup_pool(self, size=1):
        pool = lc._LeanLspPool(size)
        for w in pool.workers:
            w.alive = Mock(return_value=False)
            w.close = Mock()
            w.check_body = Mock()
        self.addCleanup(pool.close)
        return pool

    def test_prewarm_reserves_each_worker_once_and_never_runs_a_job_on_a_cold_slot(self):
        pool = self.setup_pool(2)
        unblock = threading.Event()
        self.addCleanup(unblock.set)
        started = [threading.Event() for _ in pool.workers]

        def warm(w, body, *, timeout):
            started[w.wid].set()
            unblock.wait(4)
            w.alive.return_value = True
            return self.READY

        for w in pool.workers:
            w.check_body.side_effect = lambda body, timeout, w=w: warm(w, body, timeout=timeout)
        pool.prewarm()
        pool.prewarm()
        self.assertTrue(all(e.wait(2) for e in started))
        self.assertIsNone(pool.check_body('short', timeout=0.01))
        self.assertEqual(pool.stats()['queue_expired'], 1)
        unblock.set()
        slots = [pool.q.get(timeout=2) for _ in pool.workers]
        self.assertEqual(set(slots), set(pool.workers))
        for w in slots:
            w.check_body.assert_called_once_with('#check Real.sqrt\n', timeout=lc._LSP_TIMEOUT)
        self.assertEqual(pool.stats()['warm_ok'], 2)
        self.assertTrue(pool.q.empty())

    def test_timeout_loads_mathlib_outside_the_next_request_budget(self):
        pool = self.setup_pool()
        w, = pool.workers
        w.alive.return_value = True
        warming, resume = threading.Event(), threading.Event()
        self.addCleanup(resume.set)

        def respond(body, **kwargs):
            if body == 'slow':
                w.alive.return_value = False
                return self.TIMEOUT
            if body == '#check Real.sqrt\n':
                warming.set()
                resume.wait(4)
                w.alive.return_value = True
                return self.READY
            return (True, [], 'user check', False)

        w.check_body.side_effect = respond
        pool.prewarm()
        self.assertEqual(pool.check_body('slow', timeout=8), self.TIMEOUT)
        self.assertTrue(warming.wait(2))
        self.assertIsNone(pool.check_body('early', timeout=0.01))
        resume.set()
        self.assertEqual(pool.check_body('next', timeout=2)[2], 'user check')
        self.assertEqual([c.args[0] for c in w.check_body.call_args_list], ['slow', '#check Real.sqrt\n', 'next'])
        self.assertEqual(w.check_body.call_args_list[1].kwargs['timeout'], lc._LSP_TIMEOUT)
        self.assertTrue(w.check_body.call_args.kwargs['warm_only'])
        self.assertLessEqual(w.check_body.call_args.kwargs['timeout'], 2)
        self.assertEqual(pool.stats()['warm_ok'], 1)
        self.assertEqual(pool.q.qsize(), 1)

    def test_a_depleted_budget_leaves_the_warm_worker_intact(self):
        pool = self.setup_pool()
        w, = pool.workers
        w.alive.return_value = True
        pool.prewarm()
        with patch.object(lc.time, 'monotonic', side_effect=[10., 17.95]):
            self.assertIsNone(pool.check_body('already late', timeout=8))
        w.check_body.assert_not_called()
        self.assertEqual(pool.stats()['queue_short'], 1)
        self.assertIs(pool.q.get_nowait(), w)

    def test_failed_warmup_is_bounded_and_preserves_fallback(self):
        for failure in [RuntimeError('private text'), self.TIMEOUT, (True, [], '', False), None]:
            with self.subTest(failure=failure):
                pool = self.setup_pool()
                w, = pool.workers
                w.check_body.side_effect = [failure, failure]
                pool.prewarm()
                self.assertIsNone(pool.q.get(timeout=2))
                pool.q.put(None)
                self.assertIsNone(pool.check_body('first', timeout=2))
                self.assertIsNone(pool.check_body('second', timeout=2))
                self.assertEqual(w.check_body.call_count, 2)
                stats = pool.stats()
                self.assertEqual(stats['retired'], 1)
                self.assertEqual(stats['warm_timeout' if failure == self.TIMEOUT else 'warm_failed'], 2)
                self.assertNotIn('private text', repr(stats))
                self.assertNotIn('warm_ok', stats)

    def test_a_retired_slot_does_not_disable_the_remaining_worker(self):
        pool = self.setup_pool(2)
        good, bad = pool.workers
        good.alive.return_value = True
        good.check_body.return_value = self.READY
        bad.check_body.return_value = None
        finished = threading.Event()
        original = pool._warm

        def signal(w):
            original(w)
            finished.set()

        with patch.object(pool, '_warm', side_effect=signal):
            pool.prewarm()
            self.assertTrue(finished.wait(2))
        self.assertEqual(pool.stats()['retired'], 1)
        self.assertEqual(pool.check_body('valid'), self.READY)
        self.assertEqual(pool.q.qsize(), 1)
        self.assertIs(pool.q.get_nowait(), good)

    def test_close_during_warmup_does_not_recycle_a_late_process(self):
        pool = self.setup_pool()
        w, = pool.workers
        started, unblock, done = threading.Event(), threading.Event(), threading.Event()
        self.addCleanup(unblock.set)
        original = pool._warm

        def signal(worker):
            original(worker)
            done.set()

        def respond(*args, **kwargs):
            started.set()
            unblock.wait(4)
            w.alive.return_value = True
            return self.READY

        w.check_body.side_effect = respond
        with patch.object(pool, '_warm', side_effect=signal):
            pool.prewarm()
            self.assertTrue(started.wait(2))
            pool.close()
            unblock.set()
            self.assertTrue(done.wait(2))
        self.assertGreaterEqual(w.close.call_count, 2)
        self.assertIsNone(pool.check_body('late'))
        self.assertIsNone(pool.q.get_nowait())
        with self.assertRaises(queue.Empty):
            pool.q.get_nowait()

    def test_worker_does_not_cold_start_after_unexpected_exit_in_preheated_pool(self):
        worker = lc._LeanLspWorker(0)
        with patch.object(worker, 'start') as start:
            self.assertIsNone(worker.check_body('late', warm_only=True))
            start.assert_not_called()

    def test_json_rpc_error_cannot_masquerade_as_empty_diagnostics(self):
        worker = lc._LeanLspWorker(0)
        msg = {'id': worker.req_id, 'error': {'code': -1, 'message': 'internal failure'}}
        with patch.object(worker, '_send'), patch.object(worker, '_recv', return_value=msg):
            with self.assertRaisesRegex(RuntimeError, 'diagnostics'):
                worker._wait_diag(1)

    def test_stats_snapshot_does_not_create_a_worker_or_expose_shared_state(self):
        with patch.object(lc, '_LSP_POOL', None), patch.object(lc, '_lsp_pool') as create:
            self.assertEqual(lc.lsp_pool_stats(), {})
            create.assert_not_called()
        pool = self.setup_pool()
        pool._count('warm_started')
        with patch.object(lc, '_LSP_POOL', pool):
            lc.lsp_pool_stats()['warm_started'] = 42
            self.assertEqual(lc.lsp_pool_stats(), {'warm_started': 1})
