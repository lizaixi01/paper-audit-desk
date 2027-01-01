"""共用 BACKUP_API_KEY 的渠道只在明确设置限额时合并，不访问外网。"""
from concurrent.futures import ThreadPoolExecutor
from io import BytesIO
import os
import threading
import time
import unittest
from unittest.mock import patch
from urllib.error import HTTPError

import ai_desk as desk


class SharedKey(unittest.TestCase):
    def setUp(self):
        self.enterContext(patch.dict(os.environ, {
            'DESK_AI_BACKUP_KEY_SLOTS': '2',
            'DESK_AI_PROVIDER_CONCURRENCY': 'strong=4,peer=1,backup=6,backup_alt=2',
            'STRONG_MODEL': 'example', 'PEER_MODEL': 'example',
            'BACKUP_MODEL': 'example', 'BACKUP_FALLBACK_MODEL': 'example',
            'BACKUP_API_KEY': 'test-only',
        }))
        desk.reset_providers()
        self.addCleanup(desk.reset_providers)

    def test_combined_and_individual_limits(self):
        strong, peer, backup, alt = map(desk._provider_sem, ('strong', 'peer', 'backup', 'backup_alt'))
        self.assertTrue(peer.acquire(False))
        self.assertFalse(peer.acquire(False))
        self.assertTrue(strong.acquire(False))
        self.assertFalse(alt.acquire(False))
        self.assertFalse(backup.acquire(timeout=0))
        for name in ['free', 'step', 'pirten']:
            sem = desk._provider_sem(name)
            self.assertTrue(sem.acquire(False))
            sem.release()
        peer.release()
        self.assertTrue(alt.acquire(False))
        strong.release()
        alt.release()
        # 刚才拿不到密钥名额的两个请求都应归还各自的渠道名额。
        self.assertTrue(alt.acquire(False))
        self.assertTrue(alt.acquire(False))
        alt.release()
        alt.release()

    def test_four_roles_share_two_slots(self):
        lock = threading.Lock()
        both = threading.Event()
        active = peak = 0

        def work(*args):
            nonlocal active, peak
            with lock:
                active += 1
                peak = max(active, peak)
                if active == 2:
                    both.set()
            self.assertTrue(both.wait(3))
            time.sleep(.01)
            with lock:
                active -= 1
            return 'ok', False

        with patch.object(desk, '_call_one_provider', side_effect=work), ThreadPoolExecutor(8) as pool:
            jobs = [pool.submit(desk._call_order, [name], 'test')
                    for name in ['strong', 'peer', 'backup', 'backup_alt'] * 5]
            self.assertEqual([f.result(5) for f in jobs], ['ok'] * 20)
        self.assertEqual(peak, 2)

    def test_rate_limit_stops_key_but_not_other_sources(self):
        err = HTTPError('https://example.invalid', 429, '', {}, BytesIO(b'concurrency limit'))
        with patch('urllib.request.urlopen', side_effect=err) as send:
            with self.assertRaisesRegex(RuntimeError, 'HTTP 429'):
                desk._call_order(['strong', 'peer', 'backup'], 'test')
            self.assertEqual(send.call_count, 1)
        self.assertEqual(set(desk.COOLDOWN), {'strong', 'peer', 'backup', 'backup_alt'})
        self.assertFalse(desk.DEAD)
        with patch.object(desk, '_call_one_provider', return_value=('ok', False)) as call:
            self.assertEqual(desk._call_order(['peer', 'free'], 'test'), 'ok')
            self.assertEqual(call.call_args.args[0], 'free')
            with patch.object(desk._TLS, 'deadline', time.time() + 1, create=True):
                with self.assertRaisesRegex(TimeoutError, '时长上限'):
                    desk._call_order(['backup'], 'test')
            self.assertEqual(call.call_count, 1)
        self.assertTrue(desk._provider_sem('peer').acquire(False))

    def test_unique_models_and_opt_out(self):
        def attempts():
            with patch.object(desk, '_call_one_provider', side_effect=RuntimeError('error')) as op:
                with self.assertRaisesRegex(RuntimeError, 'error'):
                    desk._call_order(['peer', 'strong', 'backup', 'free'], 'test')
                return [args.args[0] for args in op.call_args_list]

        self.assertEqual(attempts(), ['peer', 'free'])
        with patch.dict(os.environ, BACKUP_MODEL='different'):
            self.assertEqual(attempts(), ['peer', 'backup', 'free'])
        with patch.dict(os.environ, DESK_AI_BACKUP_KEY_SLOTS=''):
            desk.reset_providers()
            self.assertEqual(attempts(), ['peer', 'strong', 'backup', 'free'])
        with patch.dict(os.environ, DESK_AI_BACKUP_KEY_SLOTS='0'):
            desk.reset_providers()
            with self.assertRaises(ValueError):
                desk._provider_sem('strong')
