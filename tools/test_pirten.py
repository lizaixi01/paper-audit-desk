from contextlib import nullcontext
import json
import os
from pathlib import Path
import subprocess
import tempfile
import threading
import time
import unittest
from unittest.mock import Mock, patch

import ai_desk as desk
import pirten
import pirten_lean


THREAD = 'aaaaaaaa-bbbb-cccc-dddd-eeeeeeeeeeee'


def result(cmd, prompt=11, completion=3, thread=THREAD):
    events = [dict(type='thread.started', thread_id=thread),
              dict(type='turn.completed', usage=dict(input_tokens=prompt, output_tokens=completion))]
    return subprocess.CompletedProcess(cmd, 0, '\n'.join(map(json.dumps, events)), '')


class PirtenTests(unittest.TestCase):
    def setUp(self):
        env = patch.dict(os.environ, dict(PIRTEN_API_KEY='test-only', GITHUB_TOKEN='not-for-child',
                                          BACKUP_API_KEY='other', PIRTEN_SLOTS='1'), clear=True)
        env.start()
        self.addCleanup(env.stop)
        os.environ['PIRTEN_PROJECT'] = 'second:fixture:v1'
        bridge = patch.object(pirten_lean, 'session', side_effect=lambda *_, **kw: nullcontext(('# local test', {})))
        bridge.start()
        self.addCleanup(bridge.stop)
        batch = pirten.coding_batch()
        batch.__enter__()
        self.addCleanup(batch.__exit__, None, None, None)
        desk.reset_providers()
        self.addCleanup(desk.reset_providers)
        for d in (desk.TOKENS, desk.CALLS):
            ctx = patch.dict(d, {}, clear=True)
            ctx.start()
            self.addCleanup(ctx.stop)

    def ask(self, fn=None, role='second', paper='fixture', version='v1'):
        return pirten.coding_asks([fn or (lambda p: desk.call('pirten', p))], role, paper, version)[0]

    def test_observation_is_bound_to_one_authorized_dispatch(self):
        project = 'equiv:2401.00001:v2'
        sha = 'a' * 40
        env = dict(GITHUB_EVENT_NAME='workflow_dispatch', GITHUB_REF='refs/heads/main',
                   GITHUB_ACTOR='owner', GITHUB_REPOSITORY_OWNER='owner', GITHUB_SHA=sha,
                   GITHUB_RUN_NUMBER='65', GITHUB_RUN_ATTEMPT='1', PIRTEN_SHARD='0', PIRTEN_CHECKOUT=sha,
                   PIRTEN_OBSERVE_ONLY='1', PIRTEN_LEAN_TOOLS='1',
                   PIRTEN_QUALITY=json.dumps(dict(run=65, checked=int(time.time()), passed=19, judged=20,
                                                  pending=0, cap=32, previous=0, clean=True, window=0)),
                   PIRTEN_ENABLED=f'observe-coding:65:{sha}:{project}', PIRTEN_PROJECT=project)
        with patch.dict(os.environ, env, clear=True):
            self.assertEqual(pirten.dispatch_mode(), 'observe')
            with patch.dict(os.environ, PIRTEN_ENABLED=f'observe:65:{sha}:{project}'):
                self.assertEqual(pirten.dispatch_mode(), '')
            with patch.dict(os.environ, PIRTEN_SLOTS='32'):
                self.assertEqual(pirten.slots(), 1)
            for key, value in dict(GITHUB_EVENT_NAME='schedule', GITHUB_ACTOR='collaborator',
                                   GITHUB_REPOSITORY_OWNER='', GITHUB_RUN_ATTEMPT='2',
                                   GITHUB_SHA='b' * 40, GITHUB_RUN_NUMBER='66', PIRTEN_CHECKOUT='b' * 40,
                                   GITHUB_REF='refs/heads/feature', PIRTEN_LEAN_TOOLS='0',
                                   PIRTEN_SHARD='1', PIRTEN_PROJECT=project[:-1]+'3').items():
                with self.subTest(key=key), patch.dict(os.environ, {key: value}):
                    self.assertEqual(pirten.dispatch_mode(), '')
            for raw in ('', project + ',equiv:2401.00002:v2', 'second:2401.00001:v2',
                        'hunt:2401.00001:v2', 'equiv:fixture:v2', project + ' ', project + ':x',
                        'equiv:2401.00001:v0', 'equiv:2401.00001:*', project + '\nmode=project'):
                with self.subTest(raw=raw), patch.dict(os.environ, PIRTEN_PROJECT=raw,
                                                      PIRTEN_ENABLED=f'observe-coding:65:{sha}:{raw}'):
                    self.assertEqual(pirten.dispatch_mode(), '')

    def test_manual_project_does_not_select_observation_credentials(self):
        with patch.dict(os.environ, GITHUB_EVENT_NAME='workflow_dispatch', GITHUB_REF='refs/heads/main',
                        GITHUB_RUN_ATTEMPT='1', PIRTEN_SHARD='0'):
            for value in ('', '0', '1', 'observe', 'observe:65', 'PROJECT'):
                with patch.dict(os.environ, PIRTEN_ENABLED=value):
                    self.assertEqual(pirten.dispatch_mode(), '')
            with patch.dict(os.environ, PIRTEN_ENABLED='project'):
                self.assertEqual(pirten.dispatch_mode(), 'project')
                for key, value in [('PIRTEN_LEAN_TOOLS', '0'), ('PIRTEN_PROJECT', ''),
                                   ('PIRTEN_SHARD', '1'), ('GITHUB_EVENT_NAME', 'schedule'),
                                   ('GITHUB_RUN_ATTEMPT', '2'), ('GITHUB_REF', 'refs/tags/main')]:
                    with self.subTest(key=key), patch.dict(os.environ, {key: value}):
                        self.assertEqual(pirten.dispatch_mode(), '')

    def test_parallel_project_selection_rejects_invalid_groups(self):
        a, b = 'equiv:2401.00001:v2', 'equiv:math/9206203:v1'
        with patch.dict(os.environ, PIRTEN_PROJECT=a + ', ' + b, PIRTEN_SLOTS='32'):
            self.assertEqual(desk._provider_limit('pirten'), 2)
            self.assertTrue(pirten.requested('equiv', '2401.00001', 'v2'))
            self.assertTrue(pirten.requested('equiv', 'math/9206203', 'v1'))
            self.assertFalse(pirten.requested('equiv', '2401.00001', 'v1'))
            self.assertFalse(pirten.requested('second', '2401.00001', 'v2'))
            for item in ('', a, 'equiv:2401.00001:v3', 'second:2401.00002:v2', 'hunt:2401.00002:v2',
                         'equiv:*:v1', 'equiv:2401.00002:v*', 'equiv:2401.00002:v2\nfoo'):
                os.environ['PIRTEN_PROJECT'] = a + ',' + item
                self.assertFalse(pirten.requested_projects())
            os.environ['PIRTEN_PROJECT'] = ','.join(f'equiv:2401.{n:05d}:v1' for n in range(33))
            self.assertFalse(pirten.requested_projects())
            self.assertFalse(pirten.requested('equiv', '2401.00001', 'v1'))

    def test_project_ceiling_keeps_lower_limits_and_fails_closed_on_bad_values(self):
        os.environ['PIRTEN_PROJECT'] = ','.join(f'equiv:2401.{n:05d}:v1' for n in range(32))
        for value, want in (('', 1), ('0', 1), ('-1', 1), ('invalid', 1), ('4', 4), ('8', 8),
                            ('12', 12), ('16', 16), ('32', 32), ('33', 32), ('999', 32)):
            with self.subTest(value=value), patch.dict(os.environ, PIRTEN_SLOTS=value):
                self.assertEqual(desk._provider_limit('pirten'), want)

    def test_parallel_projects_only_open_a_client_for_a_frozen_pair(self):
        cid = 'A1.claim_1'
        s = dict(claims={cid: dict(form='A1', paper='2401.00001')}, forms={'A1': dict(version='v1')})
        os.environ.update(PIRTEN_PROJECT='equiv:2401.00001:v1,equiv:2401.00002:v2', PIRTEN_SLOTS='2')

        def check():
            ask, = desk._code_asks(s, [cid], 'equiv', [lambda _: (pirten.permitted(), pirten.proof_target())])
            return ask('test')

        self.assertEqual(check(), (False, None))
        s['forms']['A1s1'] = {}
        self.assertEqual(check(), (True, cid))
        self.assertFalse(pirten.permitted())

    def test_single_named_equiv_can_start_beside_ordinary_work(self):
        cid = 'A1.claim_1'
        s = dict(claims={cid: dict(form='A1', paper='2401.00001')},
                 forms={'A1': dict(version='v1'), 'A1s1': {}})
        self.assertIsNone(desk._equiv_router(s, {}))  # 普通的 second 项目
        os.environ.update(PIRTEN_PROJECT='equiv:2401.00001:v1', PIRTEN_SLOTS='1')
        jobs = [(desk.second_batch, s, ['other']), (desk.second, s, cid)]
        gate = threading.Barrier(2, timeout=5)

        def execute(job):
            gate.wait()
            return job[2]

        with patch.object(desk, 'llm_equiv', return_value=True):
            route = desk._equiv_router(s, {})
            self.assertIsNotNone(route)
            self.assertIsNone(route(jobs[0]))
            self.assertEqual(route(jobs[1]), '2401.00001')
            self.assertIsNone(desk._equiv_router(s, {cid: {}})(jobs[1]))
            self.assertEqual(desk._run_jobs(jobs, execute, 1, lambda: False, project_for=route),
                             [['other'], cid])
        with patch.dict(os.environ, PIRTEN_API_KEY=''):
            self.assertIsNone(desk._equiv_router(s, {}))

    def test_thirty_two_independent_clients_reuse_only_their_own_session(self):
        papers = [f'2401.{n:05d}' for n in range(32)]
        os.environ.update(PIRTEN_PROJECT=','.join(f'equiv:{p}:v1' for p in papers), PIRTEN_SLOTS='32')
        self.assertEqual(desk._provider_limit('pirten'), 32)
        # 第一轮逐步放量。所有首轮完整返回后，续做仍可达到配置上限。
        gate = threading.Barrier(32, timeout=10)
        paths, active, lock = {}, set(), threading.Lock()

        def cli(cmd, **kw):
            item = kw['input'].splitlines()[-1]
            paper, phase = item.split('/')
            path = kw['env']['CODEX_HOME']
            thread = f'aaaaaaaa-bbbb-cccc-dddd-{papers.index(paper):012d}'
            with lock:
                self.assertNotIn(paper, active)
                active.add(paper)
                if phase == '0':
                    self.assertNotIn('resume', cmd)
                    self.assertNotIn(path, paths.values())
                    paths[paper] = path
                else:
                    self.assertIn('resume', cmd)
                    self.assertIn(thread, cmd)
                    self.assertEqual(path, paths[paper])
            if phase == '1':
                gate.wait()
            Path(cmd[cmd.index('--output-last-message') + 1]).write_text(item)
            with lock:
                active.remove(paper)
            return result(cmd, thread=thread)

        def execute(item):
            paper, phase = item.split('/')
            cid = f'A{papers.index(paper) + 1}.claim_{int(phase) + 1}'
            ask, = pirten.coding_asks([lambda p: desk.call('pirten', p)], 'equiv', paper, 'v1', target=cid)
            return ask(item)

        jobs = [f'{paper}/{phase}' for paper in papers for phase in range(2)]
        with patch.object(subprocess, 'run', side_effect=cli), pirten.coding_batch():
            out = desk._run_jobs(jobs, execute, 3, lambda: False,
                                 project_for=lambda item: item.split('/')[0])
            self.assertEqual(out, jobs)
            self.assertEqual(pirten.peak(), 32)
            self.assertEqual(desk.CALLS['pirten_project'], 32)
            self.assertEqual(desk.CALLS['pirten_resume'], 32)
        self.assertTrue(all(not Path(path).exists() for path in paths.values()))
        self.assertEqual(pirten.peak(), 0)

    def test_project_pool_reserves_ordinary_capacity_and_stops_dispatch_on_deadline(self):
        os.environ.update(PIRTEN_PROJECT='equiv:2401.00001:v1,equiv:2401.00002:v1,equiv:2401.00003:v1',
                          PIRTEN_SLOTS='2')
        stop = threading.Event()
        gate = threading.Barrier(2, action=stop.set, timeout=10)
        checkpoints = []

        def execute(name):
            gate.wait()
            return name

        jobs = ['first', 'first', 'second', 'third', 'ordinary', 'ordinary']
        results = desk._run_jobs(jobs, execute, 1, stop.is_set, lambda r: checkpoints.append(len(r)),
                                 lambda key: None if key == 'ordinary' else key)
        self.assertEqual(results, ['first', 'ordinary'])
        self.assertEqual(checkpoints[-1], 2)

    def test_new_sessions_stop_on_disconnect_but_another_thread_can_finish(self):
        papers = [f'2401.{i:05d}' for i in range(3)]
        os.environ.update(PIRTEN_PROJECT=','.join(f'equiv:{p}:v1' for p in papers), PIRTEN_SLOTS='3')

        def turn(i, prompt='proof'):
            ask, = pirten.coding_asks([lambda p: desk.call('pirten', p)], 'equiv', papers[i],
                                      'v1', target=f'A{i+1}.claim_1')
            return ask(prompt)

        def run(cmd, **kw):
            if 'resume' not in cmd and pirten.starts() > 1:
                return subprocess.CompletedProcess(cmd, 1, '', 'stream disconnected')
            Path(kw['env']['CODEX_HOME'], 'reply').write_text('done')
            return result(cmd)

        with patch.object(subprocess, 'run', side_effect=run) as cli:
            self.assertEqual(pirten.dispatch_slots(3), 1)
            self.assertEqual(turn(0), 'done')
            self.assertEqual(pirten.dispatch_slots(3), 2)
            with self.assertRaises(pirten.ClientFailure):
                turn(1)
            self.assertEqual(pirten.dispatch_slots(3), 2)
            desk.COOLDOWN.clear()
            with self.assertRaisesRegex(pirten.Deferred, '暂缓开启新会话'):
                turn(2)
            with self.assertRaisesRegex(pirten.Deferred, '已中断'):
                turn(1)
            with self.assertRaisesRegex(pirten.Deferred, '相同任务'):
                turn(0)
            self.assertEqual(turn(0, 'fix the missing import'), 'done')
            self.assertIn('resume', cli.call_args.args[0])
            with self.assertRaisesRegex(pirten.Deferred, '暂缓开启新会话'):
                turn(2)
            self.assertEqual(cli.call_count, 3)
        with pirten.coding_batch():
            self.assertEqual(pirten.dispatch_slots(3), 1)
            with patch.object(subprocess, 'run', side_effect=run):
                self.assertEqual(turn(2), 'done')

    def test_one_slot_cannot_cycle_through_a_batch_before_grading(self):
        os.environ['PIRTEN_PROJECT'] = 'equiv:2401.00001:v1,equiv:2401.00002:v1'

        def run(cmd, **kw):
            Path(kw['env']['CODEX_HOME'], 'reply').write_text('answer')
            return result(cmd)

        def turn(n, text):
            ask, = pirten.coding_asks([lambda p: desk.call('pirten', p)], 'equiv', f'2401.0000{n}',
                                      'v1', target=f'A{n}.claim_1')
            return ask(text)

        with patch.object(subprocess, 'run', side_effect=run) as cli:
            self.assertEqual(turn(1, 'proof'), 'answer')
            with self.assertRaisesRegex(pirten.Deferred, '等待平台判卷'):
                turn(2, 'another proof')
            self.assertEqual(turn(1, 'fix type mismatch'), 'answer')
            self.assertIn('resume', cli.call_args.args[0])
            self.assertEqual((pirten.peak(), pirten.starts()), (1, 2))
            self.assertEqual(cli.call_count, 2)
            self.assertNotIn('2401.00002', pirten.handoff([]))

    def test_no_model_switch_inside_one_project(self):
        def run(cmd, **kw):
            Path(kw['env']['CODEX_HOME'], 'reply').write_text('answer')
            return result(cmd)

        with patch.object(subprocess, 'run', side_effect=run) as cli:
            self.ask()('first part')
            with patch.dict(os.environ, PIRTEN_MODEL='gpt-alternate'), self.assertRaisesRegex(pirten.Deferred, '禁止切换'):
                self.ask()('second part')
        cli.assert_called_once()

    def test_context_and_activity_handoff_keep_last_answer_without_opening_more_calls(self):
        def run(cmd, **kw):
            home = Path(kw['env']['CODEX_HOME'])
            (home / 'reply').write_text('finished work')
            d = home / 'sessions'
            d.mkdir(exist_ok=True)
            usage = dict(last_token_usage=dict(total_tokens=active), total_token_usage=dict(total_tokens=900000))
            event = dict(type='event_msg', payload=dict(type='token_count', info=usage))
            (d / 'rollout-fixture.jsonl').write_text(json.dumps(event) + '\n{"token_count"')
            r = result(cmd, prompt=900000)
            item = json.dumps(dict(type='item.completed', item=dict(type='mcp_tool_call')))
            r.stdout += ('\n' + item) * steps
            return r

        for active, steps, stop in [(180000, 2, True), (3500, 78, True), (179999, 77, False)]:
            with self.subTest(active=active, steps=steps), pirten.coding_batch(), \
                    patch.object(subprocess, 'run', side_effect=run) as cli:
                self.assertEqual(self.ask()('draft'), 'finished work')
                if stop:
                    with self.assertRaisesRegex(pirten.Deferred, '交接点'):
                        self.ask()('next target')
                    cli.assert_called_once()
                    self.assertIn('到达交接点', pirten.handoff([]))
                else:
                    self.assertEqual(self.ask()('next target'), 'finished work')
                    self.assertEqual(cli.call_count, 2)

    def test_handoff_contains_only_safe_receipts(self):
        os.environ['PIRTEN_PROJECT'] = 'equiv:2401.00007:v2'
        ask, = pirten.coding_asks([lambda p: desk.call('pirten', p)], 'equiv', '2401.00007',
                                  'v2', target='A12.claim_3')
        with tempfile.TemporaryDirectory() as folder:
            target = Path(folder, 'pirten', 'HANDOFF.md')
            desk.write(folder, dict(results=[]))
            self.assertFalse(target.exists())
            failed = subprocess.CompletedProcess([], 1, '', 'HTTP 429 test-only diagnostic')
            with patch.object(subprocess, 'run', return_value=failed), self.assertRaises(pirten.RateLimited):
                ask('private instruction')
            desk.write(folder, dict(results=[dict(kind='second', claim='A12.claim_3',
                                                 equiv=dict(ok=False, errors=['another diagnostic']))]))
            note = target.read_text()
            self.assertEqual(note.count('## '), 5)
            template = (Path(__file__).resolve().parents[1] / 'HANDOFF.md').read_text()
            self.assertEqual([line for line in note.splitlines() if line.startswith('## ')],
                             [line for line in template.splitlines() if line.startswith('## ')])
            self.assertIn('2401.00007v2', note)
            self.assertIn('lean/Audit/A12s3.lean', note)
            self.assertIn('尚无成功回执', note)
            self.assertIn('429', note)
            for value in ('diagnostic', 'private instruction', 'test-only', THREAD, folder):
                self.assertNotIn(value, note)

    def test_warmup_rechecks_admission_and_defers_without_consuming_a_project(self):
        os.environ.update(PIRTEN_PROJECT='equiv:2401.00001:v1,equiv:2401.00002:v1', PIRTEN_SLOTS='2')

        def turn(i):
            ask, = pirten.coding_asks([lambda p: desk.call('pirten', p)], 'equiv', f'2401.0000{i}',
                                      'v1', target=f'A{i}.claim_1')
            return ask('proof')

        def run(cmd, **kw):
            if pirten.starts() == 1:
                with self.assertRaisesRegex(pirten.Deferred, '前一轮'):
                    turn(2)
            Path(kw['env']['CODEX_HOME'], 'reply').write_text('ok')
            return result(cmd)

        with patch.object(subprocess, 'run', side_effect=run) as cli:
            self.assertEqual(turn(1), 'ok')
            self.assertEqual(turn(2), 'ok')
            self.assertEqual(cli.call_count, 2)
        self.assertEqual(pirten.dispatch_slots(2), 2)

    def test_complete_reply_releases_next_paper_before_current_job_finishes(self):
        os.environ.update(PIRTEN_PROJECT='equiv:2401.00001:v1,equiv:2401.00002:v1', PIRTEN_SLOTS='2')
        waiting, second = threading.Event(), threading.Event()
        checkpoint, observed = [], []
        original_wait = desk.wait

        def wait(*args, **kwargs):
            waiting.set()
            return original_wait(*args, **kwargs)

        def run(cmd, **kwargs):
            Path(kwargs['env']['CODEX_HOME'], 'reply').write_text('ok')
            return result(cmd)

        def execute(i):
            ask, = pirten.coding_asks([lambda p: desk.call('pirten', p)], 'equiv', f'2401.0000{i}',
                                      'v1', target=f'A{i}.claim_1')
            if i == 1:
                self.assertTrue(waiting.wait(3))
                self.assertFalse(second.is_set())
                reply = ask('first')
                # 同一篇还在独立验收。此时没有普通任务完成来唤醒调度器。
                observed.append(second.wait(3))
                return reply
            reply = ask('second')
            second.set()
            return reply

        with patch.object(desk, 'wait', side_effect=wait), patch.object(subprocess, 'run', side_effect=run):
            rows = desk._run_jobs([1, 2], execute, 1, lambda: False,
                                  lambda done: checkpoint.append(sorted(done)), project_for=str)
        self.assertEqual(observed, [True])
        self.assertNotIn([], checkpoint)
        self.assertEqual(rows, ['ok', 'ok'])
        self.assertEqual(pirten.starts(), 2)

    def test_no_extra_launch_when_the_first_project_times_out(self):
        os.environ.update(PIRTEN_PROJECT='equiv:2401.00001:v1,equiv:2401.00002:v1', PIRTEN_SLOTS='2')

        def execute(i):
            ask, = pirten.coding_asks([lambda p: desk._call_order(['pirten'], p, profile='equiv')],
                                      'equiv', f'2401.0000{i}', 'v1', target=f'A{i}.claim_1')
            try:
                ask('proof')
            except (TimeoutError, pirten.Deferred) as e:
                return type(e)

        with patch.object(subprocess, 'run', side_effect=subprocess.TimeoutExpired('codex', 900)) as cli:
            results = desk._run_jobs([1, 2], execute, 1, lambda: False, project_for=str)
        self.assertEqual(results, [TimeoutError, pirten.Deferred])
        self.assertEqual(cli.call_count, 1)
        self.assertEqual(desk.CALLS['pirten_failed'], 1)
        self.assertEqual(desk.CALLS['pirten_deferred'], 1)

    def test_cooldown_before_launch_is_only_a_deferral(self):
        desk.COOLDOWN['pirten'] = time.time() + 60
        with patch.object(subprocess, 'run') as cli, self.assertRaises(pirten.Deferred):
            self.ask()('proof')
        cli.assert_not_called()
        self.assertEqual(pirten.starts(), 0)

    def test_only_matching_unstaged_existing_proofs_get_parallel_slots(self):
        s = dict(claims={'A1.claim_1': dict(form='A1', paper='2401.00001')},
                 forms={'A1': dict(version='v1'), 'A1s1': {}})
        cid = 'A1.claim_1'
        with patch.dict(os.environ, PIRTEN_PROJECT='equiv:2401.00001:v1,equiv:2401.00002:v1',
                        PIRTEN_SLOTS='2'), patch.object(desk, 'llm_equiv', return_value=True) as allowed:
            single = (desk.second, s, cid)
            group = (desk.equiv_batch, s, [cid])
            self.assertEqual(desk._parallel_project(s, single, {}), '2401.00001')
            self.assertEqual(desk._parallel_project(s, group, {}), '2401.00001')
            self.assertIsNone(desk._parallel_project(s, group, {cid: {}}))
            self.assertIsNone(desk._parallel_project(s, (desk.second_batch, s, [cid]), {}))
            allowed.return_value = False
            self.assertIsNone(desk._parallel_project(s, single, {}))
            allowed.return_value = True
            s['forms'].pop('A1s1')
            self.assertIsNone(desk._parallel_project(s, single, {}))

    def test_isolated_cli_and_accounting(self):
        def run(cmd, **kw):
            self.assertEqual(cmd[:2], ['codex', 'exec'])
            self.assertNotIn('--ephemeral', cmd)
            self.assertEqual(cmd[cmd.index('--effort') + 1], 'high')
            self.assertIn('read-only', cmd)
            self.assertEqual(kw['input'], 'prompt')
            self.assertNotIn('prompt', cmd)
            self.assertNotIn('test-only', cmd)
            self.assertNotIn('GITHUB_TOKEN', kw['env'])
            self.assertNotIn('BACKUP_API_KEY', kw['env'])
            self.assertEqual(list(kw['cwd'].iterdir()), [kw['cwd'] / 'AGENTS.md'])
            rules = (kw['cwd'] / 'AGENTS.md').read_text()
            self.assertIn('equiv_check', rules)
            self.assertNotIn('test-only', rules)
            cfg = (Path(kw['env']['CODEX_HOME']) / 'config.toml').read_text()
            self.assertIn('approvals_reviewer = "user"', cfg)
            self.assertIn('model_post_turn_compact_threshold_percent = 0', cfg)
            self.assertIn('model_auto_compact_token_limit = 250000', cfg)
            self.assertIn('shell_tool = false', cfg)
            self.assertIn('stream_idle_timeout_ms = 900000', cfg)
            self.assertIn('stream_max_retries = 0', cfg)
            self.assertNotIn('test-only', cfg)
            Path(cmd[cmd.index('--output-last-message') + 1]).write_text('answer')
            return result(cmd)
        with patch.object(subprocess, 'run', run):
            self.assertEqual(self.ask(desk.chain(None)[0])('prompt'), 'answer')
        self.assertEqual(desk.TOKENS['pirten']['completion'], 3)
        self.assertEqual(desk.TOKENS['pirten']['prompt'], 11)
        self.assertEqual(desk.CALLS['pirten'], 1)
        self.assertEqual(desk._TLS.last_call['provider'], 'pirten')

    def test_no_key_no_change(self):
        del os.environ['PIRTEN_API_KEY']
        self.assertNotIn('pirten', desk._free_rotation())
        self.assertFalse(desk.configured('pirten'))

    def test_only_the_selected_coding_project_can_start(self):
        with patch.object(subprocess, 'run') as cli:
            for fn in [lambda p: desk.call('pirten', p), self.ask(role='equiv'), self.ask(role='review'),
                       self.ask(paper='unrelated'), self.ask(version='v2')]:
                with self.assertRaisesRegex(RuntimeError, '指定的 Lean 编程项目'):
                    fn('p')
                desk.COOLDOWN.clear()
            with patch.dict(os.environ, PIRTEN_PROJECT=''):
                self.assertFalse(self.ask(lambda p: pirten.permitted())('p'))
            with patch.dict(os.environ, PIRTEN_LEAN_TOOLS='0'):
                self.assertFalse(self.ask(lambda p: pirten.permitted())('p'))
            with patch.object(pirten_lean, 'session', return_value=nullcontext(('', {}))):
                with self.assertRaisesRegex(RuntimeError, '连接 Lean 检查工具'):
                    self.ask()('p')
            cli.assert_not_called()
        with patch.object(desk, 'call', return_value='other') as call:
            desk.COOLDOWN.clear()
            self.assertEqual(desk.review_llm('review'), 'other')
            self.assertNotEqual(call.call_args.args[0], 'pirten')

    def test_resume_in_workers_and_only_count_new_usage(self):
        homes = []

        def run(cmd, **kw):
            home = Path(kw['env']['CODEX_HOME'])
            homes.append(home)
            self.assertEqual('resume' in cmd, len(homes) > 1)
            if len(homes) > 1:
                self.assertIn(THREAD, cmd)
            reply = home / 'reply'
            self.assertFalse(reply.exists())
            reply.write_text('result ' + kw['input'])
            return result(cmd, 11 * len(homes), 3 * len(homes))

        with pirten.coding_batch(), patch.object(subprocess, 'run', side_effect=run):
            one = self.ask()
            self.assertEqual(one('draft'), 'result draft')
            self.assertEqual(desk._map_deadline(['fix'], lambda p: self.ask()(p)), ['result fix'])
            self.assertEqual(homes[0], homes[1])
            self.assertEqual((desk.TOKENS['pirten']['prompt'], desk.TOKENS['pirten']['completion']), (22, 6))
            self.assertEqual((desk.CALLS['pirten_project'], desk.CALLS['pirten_resume']), (1, 1))
            self.assertEqual([c.kwargs['resume'] for c in pirten_lean.session.call_args_list], [False, True])
        self.assertFalse(homes[0].exists())
        self.assertFalse(pirten.permitted())
        with self.assertRaisesRegex(RuntimeError, '指定的 Lean 编程项目'):
            one('closed')

    def test_interrupted_project_cannot_be_silently_restarted(self):
        def run(cmd, **kw):
            Path(kw['env']['CODEX_HOME'], 'reply').write_text('not enough')
            return result(cmd, thread='bad')
        with patch.object(subprocess, 'run', side_effect=run) as cli:
            with self.assertRaisesRegex(RuntimeError, '确认本次编程会话'):
                self.ask()('p')
            desk.COOLDOWN.clear()
            with self.assertRaisesRegex(RuntimeError, '已中断'):
                self.ask()('retry')
            self.assertEqual(cli.call_count, 1)

    def test_without_a_provider_leave_the_original_retry_time(self):
        jobs = [dict(id='2601.00001', issue=1)]
        with patch.dict(os.environ, {}, clear=True), patch.object(desk, 'screens', return_value=jobs), \
                patch.object(desk.lean_desk, 'state', return_value=dict(forms={}, claims={})), \
                patch.object(desk, 'screen') as fn:
            self.assertFalse(desk.sweep(None, lane='fast')['results'])
        fn.assert_not_called()

    def test_no_same_family_vote(self):
        _, options = desk._second_candidates(dict(provider='free', model='openai/gpt-6.3-astra'))
        self.assertNotIn('pirten', options)
        _, options = desk._second_candidates(dict(provider='strong', model='qwen4-max'))
        self.assertIn('pirten', options)

    def test_failure_redacted_and_cooled(self):
        failed = subprocess.CompletedProcess([], 1, '', 'HTTP 429 test-only')
        with patch.object(subprocess, 'run', return_value=failed) as cli:
            for _ in range(2):
                with self.assertRaises(RuntimeError) as e:
                    self.ask()('p')
                self.assertNotIn('test-only', str(e.exception))
                self.assertTrue(desk.lean_desk.transient(str(e.exception)))
            self.assertEqual(cli.call_count, 1)

    def test_auth_dead_and_fallback(self):
        failed = subprocess.CompletedProcess([], 1, '', 'HTTP 402')
        with patch.object(subprocess, 'run', return_value=failed):
            with self.assertRaises(RuntimeError):
                self.ask()('p')
        self.assertIn('pirten', desk.DEAD)
        with patch.object(desk, 'call', return_value='other') as call:
            self.assertEqual(desk.llm('p'), 'other')
            self.assertNotEqual(call.call_args.args[0], 'pirten')

    def test_first_429_stops_new_calls_without_disabling_other_providers(self):
        with patch.object(pirten, 'complete', side_effect=pirten.RateLimited('HTTP 429')) as cli:
            with self.assertRaisesRegex(RuntimeError, 'HTTP 429'):
                desk.call('pirten', 'p')
            desk.COOLDOWN.clear()
            with self.assertRaisesRegex(RuntimeError, '没有可用'):
                desk.call('pirten', 'p')
            self.assertEqual(cli.call_count, 1)
            self.assertEqual(desk.CALLS['pirten_429_unknown'], 1)
            self.assertEqual(desk.DEAD, {'pirten'})
            self.assertGreater(desk.PIRTEN_BACKOFF.until, time.time())
        with patch.object(desk, 'call', return_value='ok') as other:
            self.assertEqual(desk.llm('p'), 'ok')
            self.assertNotEqual(other.call_args.args[0], 'pirten')

    def test_retry_after_and_daily_reset_without_leaking_server_text(self):
        midnight = 1798300800  # 2026-12-27 00:00 上海时间
        now = midnight - 40
        daily = pirten.RateLimited('HTTP 429 daily quota reached test-only', now=now)
        self.assertEqual(daily.until, midnight)
        self.assertNotIn('test-only', str(daily))
        for header in ['Retry-After: 100', 'retry_after": 100', 'retry-after: Sat, 26 Dec 2026 16:01:00 GMT']:
            limited = pirten.RateLimited('HTTP 429 ' + header, now=now)
            self.assertEqual(limited.until, midnight + 60)
        guard = pirten.Backoff()
        guard.load([dict(at='2026-12-26T15:59:20Z', pirten_retry_at=midnight + 60)], midnight)
        self.assertEqual(guard.until, midnight + 60)  # 服务器要求的等待可跨北京时间零点

    def test_single_429_is_shared_without_guessing_a_daily_limit(self):
        now = 1798300800 - 3600
        guard = pirten.Backoff()
        self.assertEqual(guard.limited(pirten.RateLimited('HTTP 429', now), now), now + 600)
        rows = [dict(at='2026-12-26T15:00:00Z', fails={'pirten': {'HTTP 429 限流': 1}})]
        other = pirten.Backoff()
        for offset, expected in [(30, now + 600), (599, now + 600), (600, 0)]:
            other.load(rows, now + offset)
            self.assertEqual(other.until, expected)
        other = pirten.Backoff()
        other.load([dict(rows[0], pirten_retry_at=now + 30)], now + 1)
        self.assertEqual(other.until, now + 30)
        self.assertEqual(other.limited(pirten.RateLimited('HTTP 429', now + 31), now + 31), now + 1231)

    def test_429_reasons_are_safe_and_only_explicit_daily_limits_wait_for_midnight(self):
        now = 1798300800 - 3600
        for reason, kind in [('daily_quota_exceeded', 'daily'), ('已达到当日上限', 'daily'),
                             ('并发排队', 'concurrency'), ('too many concurrent requests', 'concurrency'),
                             ('tokens per minute', 'minute'), ('RPM', 'minute'), ('too many requests', 'unknown')]:
            with self.subTest(reason=reason):
                err = pirten.RateLimited('HTTP 429 test-only ' + reason, now)
                self.assertEqual(err.category, kind)
                self.assertEqual(err.until, 1798300800 if kind == 'daily' else 0)
                self.assertNotIn('test-only', repr(vars(err)) + str(err))
        err = pirten.RateLimited('HTTP 429 Retry-After: 95', now)
        self.assertEqual(pirten.Backoff().limited(err, now), now + 95)

    def test_cross_lane_backoff_expires_without_sliding_on_every_sweep(self):
        rows = [dict(at='2026-12-26T15:23:43Z', lane='slow', fails={'pirten': {'HTTP 429 限流': 41}}),
                dict(at='2026-12-26T15:24:29Z', lane='fast', fails={'pirten': {'HTTP 429 限流': 32}})]
        guard = pirten.Backoff()
        midnight = 1798300800
        guard.load(rows, midnight - 1200)
        self.assertEqual(guard.until, midnight)
        guard.load(rows + [dict(at='2026-12-26T15:40:00Z', pirten_retry_at=midnight)], midnight)
        self.assertEqual(guard.until, 0)
        guard = pirten.Backoff()
        guard.load(rows + [dict(calls={'pirten': 1})], midnight - 1200)
        self.assertEqual(guard.until, 0)
        guard.limited(pirten.RateLimited('HTTP 429'), midnight - 2500)
        guard.succeeded()
        self.assertEqual(guard.until, midnight - 1900)
        self.assertEqual(guard.delay, 600)

    def test_paused_provider_does_not_push_unattempted_screens_back(self):
        jobs = [dict(id=f'2601.0000{i}', issue=i) for i in range(5)]
        until = int(time.time()) + 2000
        def load(name, default=None):
            return [dict(pirten_retry_at=until)] if name == 'ai_usage.json' else default
        with patch.dict(os.environ, dict(BACKUP_API_KEY='')), patch.object(desk, 'screens', return_value=jobs), \
                patch.object(desk.ci, 'load', side_effect=load), patch.object(desk, 'usage', return_value=None), \
                patch.object(desk.lean_desk, 'state', return_value=dict(forms={}, claims={})), \
                patch.object(desk, 'screen') as fn:
            result = desk.sweep(None, lane='fast', workers=1)
        fn.assert_not_called()
        self.assertEqual(result['results'], [])
        self.assertEqual(result['pirten_retry_at'], until)

    def test_index_failure_is_not_acceptance(self):
        reply = dict(formalisable=True, mathlib=['Nat'], claim='x')
        with patch.dict(os.environ, {}, clear=True), patch.object(desk, 'mathlib_names', return_value=None), \
                patch.object(desk, '_mcp_missing_mathlib', return_value=None):
            with self.assertRaisesRegex(RuntimeError, 'Mathlib'):
                desk.screen(dict(id='2401.00001'), ask=lambda p: json.dumps(reply))

    def test_single_slot_and_trial(self):
        self.assertEqual(desk._provider_limit('pirten'), 1)
        with patch.object(desk, 'call', return_value='ok') as call:
            self.assertEqual(self.ask(desk.chain(None)[0])('p'), 'ok')
            self.assertEqual(call.call_args.args[0], 'pirten')

    def test_busy_slot_queues_even_with_configured_but_broke_backups(self):
        desk.DEAD.update({'free', 'backup', 'backup_alt', 'strong', 'peer'})
        with patch.object(desk._TLS, 'deadline', time.time() + 1200, create=True):
            for ask in (desk.chain(None)[0], desk.equiv_chain(None)[0], desk.equiv_chain(None, 1)[0]):
                sem = Mock()
                sem.acquire.side_effect = lambda timeout: timeout > 3
                with patch.object(desk, '_provider_sem', return_value=sem), \
                        patch.object(pirten, 'complete', return_value=('lean', {})) as cli:
                    self.assertEqual(self.ask(ask)('p'), 'lean')
                    self.assertEqual(cli.call_args.kwargs['timeout'], 900)
                    sem.release.assert_called_once()

    def test_turn_must_fit_remaining_round(self):
        with patch.object(desk._TLS, 'deadline', time.time() + 131, create=True), \
                patch.object(pirten, 'complete', return_value=('lean', {})) as cli:
            self.assertEqual(self.ask(desk.equiv_chain(None)[0])('p'), 'lean')
        self.assertLessEqual(cli.call_args.kwargs['timeout'], 131)
        self.assertGreater(cli.call_args.kwargs['timeout'], 0)

    def test_only_named_equivalence_project_checks_one_pair_at_a_time(self):
        ids = ['A12.claim_1', 'A12.claim_2']
        s = dict(claims={cid: dict(form='A12', paper='fixture') for cid in ids},
                 forms={'A12': dict(version='v1'), 'A12s1': {}, 'A12s2': {}})
        calls = []

        def one(state, cid, *args, **kw):
            ask, = desk._code_asks(state, [cid], 'equiv', [lambda _: pirten.proof_target()])
            calls.append(ask('test'))
            return dict(ok=True)

        with patch.object(desk, 'llm_equiv', return_value=True) as allowed, \
                patch.object(desk, '_try_auto_equiv', return_value=None) as auto, \
                patch.object(desk.maxlean_mcp, 'available', return_value=False), \
                patch.object(desk, '_run_equiv', side_effect=one), \
                patch.object(desk, '_run_equiv_batch', return_value=dict.fromkeys(ids, {})) as group, \
                patch.object(desk.lean_desk, 'auto_equiv_key', return_value='test'), pirten.proof_series():
            desk.equiv_batch(s, ids)
            group.assert_called_once()
            self.assertEqual(calls, [])
            with patch.dict(os.environ, PIRTEN_PROJECT='equiv:fixture:v1'):
                self.assertEqual([r['claim'] for r in desk.equiv_batch(s, ids)], ids)
                # 模拟普通渠道先做完首条，最后一条不能再单独开新客户端。
                self.assertEqual(calls, [ids[0], None])
                self.assertEqual(auto.call_count, 2)
                group.assert_called_once()
                # 速通解决第一条后，剩下一条照旧交给普通渠道，不开启单题会话。
                auto.side_effect = lambda state, cid, *a: dict(ok=True, auto=True) if cid == ids[0] else None
                rows = desk.equiv_batch(s, ids)
                self.assertEqual([r['claim'] for r in rows], ids)
                self.assertTrue(rows[0]['equiv']['auto'])
                self.assertEqual(calls, [ids[0], None, None])
                # 两条重复记录不能触发开工。
                self.assertEqual(len(desk.equiv_batch(s, [ids[1], ids[1]])), 1)
                self.assertEqual(calls, [ids[0], None, None, None])
                allowed.return_value = False
                desk.equiv_batch(s, ids)
                self.assertEqual(group.call_count, 2)
                self.assertEqual(len(calls), 4)

    def test_project_preflight_keeps_maxlean_success_and_other_results_on_error(self):
        ids = ['A12.claim_1', 'A12.claim_2', 'A12.claim_3']
        s = dict(claims={cid: dict(form='A12', paper='fixture') for cid in ids},
                 forms={'A12': dict(version='v1'), 'A12s1': {}, 'A12s2': {}, 'A12s3': {}})
        mcp = lambda state, cid, *a: dict(ok=True, mcp=True) if cid == ids[0] else None
        with patch.dict(os.environ, PIRTEN_PROJECT='equiv:fixture:v1'), \
                patch.object(desk, 'llm_equiv', return_value=True), \
                patch.object(desk, '_try_auto_equiv', return_value=None), \
                patch.object(desk.maxlean_mcp, 'available', return_value=True), \
                patch.object(desk.maxlean_mcp, 'default_client', return_value=Mock(concurrency=2)), \
                patch.object(desk, '_mcp_try_solve_equiv_oneshot', side_effect=mcp) as check, \
                patch.object(desk, '_run_equiv', side_effect=[dict(ok=True), RuntimeError('failed')]) as writer, \
                patch.object(desk.lean_desk, 'auto_equiv_key', return_value='test'), pirten.proof_series():
            rows = desk.equiv_batch(s, ids)
        self.assertEqual(check.call_count, 3)
        self.assertEqual(writer.call_count, 2)
        self.assertTrue(rows[0]['equiv']['mcp'])
        self.assertTrue(rows[1]['equiv']['ok'])
        self.assertFalse(rows[2]['equiv']['ok'])

    def test_series_gate_is_bound_to_the_pair_project_and_reserved_time(self):
        key = ('equiv', 'fixture', 'v1')
        first, second = 'A12.claim_1', 'A12.claim_2'
        os.environ['PIRTEN_PROJECT'] = ':'.join(key)
        def run(cid, fn):
            ask, = pirten.coding_asks([fn], *key, target=cid)
            return ask(cid)
        with pirten.proof_series():
            self.assertFalse(run(first, lambda _: pirten.permitted()))
            with pirten.proof_series(('equiv', 'other', 'v1'), [first, second]):
                self.assertFalse(run(first, lambda _: pirten.permitted()))
            with pirten.proof_series(key, [first, second]), \
                    patch.object(desk._TLS, 'timeout', 900, create=True), \
                    patch.object(time, 'time', return_value=1000), \
                    patch.object(desk._TLS, 'deadline', 2919, create=True), \
                    patch.object(pirten, 'complete', return_value=('candidate', {})) as cli:
                self.assertFalse(run('A12.claim_3', lambda _: pirten.permitted()))
                self.assertFalse(run(None, lambda _: pirten.permitted()))
                with self.assertRaises(pirten.Deferred):
                    run(first, lambda p: desk.call('pirten', p))
                cli.assert_not_called()
                desk._TLS.deadline = 3100
                self.assertEqual(run(first, lambda p: desk.call('pirten', p)), 'candidate')
                self.assertEqual(cli.call_args.kwargs['timeout'], 1080)
            self.assertFalse(run(first, lambda _: pirten.permitted()))
            # 已完成首轮的同篇会话允许续做剩余单条，仍须为冻结目标。
            pirten._batch.get().project((*key, 'gpt-test')).thread_id = THREAD
            self.assertTrue(run(second, lambda _: pirten.permitted()))
            self.assertFalse(run(second, lambda _: pirten.needs_followup_time()))
            self.assertFalse(run(None, lambda _: pirten.permitted()))

    def test_two_real_targets_reuse_one_client_history_after_precheck(self):
        ids = ['A12.claim_1', 'A12.claim_2']
        s = dict(claims={cid: dict(form='A12', paper='fixture') for cid in ids},
                 forms={'A12': dict(version='v1'), 'A12s1': {}, 'A12s2': {}})
        runs = []

        def cli(cmd, **kw):
            runs.append((pirten.proof_target(), cmd, kw['env']['CODEX_HOME']))
            Path(cmd[cmd.index('--output-last-message') + 1]).write_text('candidate')
            return result(cmd)

        def one(state, cid, *args, **kw):
            ask, = desk._code_asks(state, [cid], 'equiv', [lambda p: desk.call('pirten', p)])
            return dict(ok=ask(cid) == 'candidate')

        with patch.dict(os.environ, PIRTEN_PROJECT='equiv:fixture:v1'), pirten.proof_series(), \
                patch.object(desk, 'llm_equiv', return_value=True), \
                patch.object(desk, '_try_auto_equiv', return_value=None), \
                patch.object(desk.maxlean_mcp, 'available', return_value=False), \
                patch.object(desk, '_run_equiv', side_effect=one), \
                patch.object(desk.lean_desk, 'auto_equiv_key', return_value='test'), \
                patch.object(subprocess, 'run', side_effect=cli):
            rows = desk.equiv_batch(s, ids)
        self.assertEqual([row['equiv']['ok'] for row in rows], [True, True])
        self.assertEqual([r[0] for r in runs], ids)
        self.assertNotIn('resume', runs[0][1])
        self.assertIn('resume', runs[1][1])
        self.assertIn(THREAD, runs[1][1])
        self.assertEqual(runs[0][2], runs[1][2])
        self.assertEqual(desk.CALLS['pirten_project'], 1)
        self.assertEqual(desk.CALLS['pirten_resume'], 1)

    def test_only_existing_equivalence_exposes_a_target(self):
        s = dict(claims={'A12.claim_2': dict(paper='fixture', form='A12')},
                 forms={'A12': dict(version='v1'), 'A12s2': {}})
        def bound_target(role):
            call, = desk._code_asks(s, ['A12.claim_2'], role, [lambda p: pirten._task.get()[2]])
            return call('prompt')
        self.assertIsNone(bound_target('second'))
        self.assertEqual(bound_target('equiv'), 'A12.claim_2')
        del s['forms']['A12s2']
        self.assertIsNone(bound_target('equiv'))
        self.assertIsNone(pirten._task.get())

    def test_interruption_is_not_a_request_or_global_cooldown(self):
        def ask():
            return self.ask(lambda p: desk._call_order(['pirten'], p, profile='equiv'))('verify')
        with patch.object(subprocess, 'run', side_effect=subprocess.TimeoutExpired('codex', 900)) as cli:
            with self.assertRaises(TimeoutError):
                ask()
            with self.assertRaisesRegex(pirten.Deferred, '已中断'):
                ask()
            cli.assert_called_once()
        self.assertEqual(desk.CALLS['pirten_failed'], 1)
        self.assertEqual(desk.CALLS['pirten_deferred'], 1)
        self.assertEqual(pirten.starts(), 1)
        self.assertNotIn('pirten', desk.COOLDOWN)

    def test_sweep_budget_only_grows_for_enabled_named_equivalence(self):
        budget = desk._sweep_budget
        self.assertEqual(budget('slow', None, None), desk.BUDGET_SLOW)
        os.environ['PIRTEN_PROJECT'] = 'equiv:fixture:v1'
        self.assertEqual(budget('slow', None, None), 3000)
        self.assertGreaterEqual(3000, desk.PIRTEN_PROOF_MAX_SECONDS + desk.PIRTEN_TURN_SECONDS
                                + 2 * desk.PIRTEN_VERIFY_SECONDS)
        self.assertEqual(budget('fast', None, None), desk.BUDGET_FAST)
        self.assertEqual(budget('all', None, None), 0)
        self.assertEqual(budget('slow', Mock(), None), 0)
        for env in (dict(PIRTEN_API_KEY=''), dict(PIRTEN_PROJECT=''), dict(PIRTEN_LEAN_TOOLS='0'),
                    dict(PIRTEN_PROJECT='equiv:bad')):
            with patch.dict(os.environ, env):
                self.assertEqual(budget('slow', None, None), desk.BUDGET_SLOW)
        with patch.dict(os.environ, DESK_AI_BUDGET='680'):
            self.assertEqual(budget('slow', None, None), 680)
            self.assertEqual(budget('slow', None, 350), 350)
            self.assertEqual(budget('slow', None, 0), 0)

    def test_dont_start_a_proof_in_the_tail_of_a_round(self):
        os.environ['PIRTEN_PROJECT'] = 'equiv:fixture:v1'
        ask, = pirten.coding_asks([lambda p: desk._call_order(['pirten'], p, profile='equiv')],
                                  'equiv', 'fixture', 'v1', target='A12.claim_2')
        with patch.object(desk._TLS, 'deadline', time.time() + 99, create=True), \
                patch.object(pirten, 'complete', return_value=('ok', {})) as cli:
            for left in (99, 200, 540, 959):
                desk._TLS.deadline = time.time() + left
                with self.assertRaisesRegex(pirten.Deferred, '时长上限'):
                    ask('p')
            cli.assert_not_called()
            self.assertNotIn('pirten_failed', desk.CALLS)
            desk._TLS.deadline = time.time() + 980
            self.assertEqual(ask('p'), 'ok')
            self.assertGreaterEqual(cli.call_args.kwargs['timeout'], 900)
            self.assertLessEqual(cli.call_args.kwargs['timeout'], 920)

    def test_long_proof_borrows_unused_time_but_reserves_verification(self):
        os.environ['PIRTEN_PROJECT'] = 'equiv:fixture:v1'
        ask, = pirten.coding_asks([lambda p: desk._call_order(['pirten'], p, profile='equiv')],
                                  'equiv', 'fixture', 'v1', target='A12.claim_2')
        with patch.object(desk._TLS, 'deadline', 3100, create=True), patch.object(time, 'time', return_value=1000), \
                patch.object(pirten, 'complete', return_value=('ok', {})) as cli:
            self.assertEqual(ask('first'), 'ok')
            self.assertEqual(cli.call_args.kwargs['timeout'], 1800)
            # 首轮实际只用了五分钟。继续写第二条时按剩余时间计算，不再卡在第 15 分钟。
            desk._TLS.deadline = 2800
            self.assertEqual(ask('another'), 'ok')
            self.assertEqual(cli.call_args.kwargs['timeout'], 1740)
            desk._TLS.deadline = 1900
            with self.assertRaises(pirten.Deferred):
                ask('too late')
            self.assertEqual(cli.call_count, 2)

    def test_interrupted_cli_only_exposes_safe_error_categories(self):
        for rc, msg, reason in ((-9, '', '客户端被终止'), (1, 'stream disconnected', '连接中断'),
                                (1, 'context_length_exceeded', '上下文超限'), (1, 'turn.failed', '编程轮次失败'),
                                (1, '', '客户端异常退出'), (0, '', '缺少完成事件')):
            with self.subTest(rc=rc, msg=msg), pirten.coding_batch():
                desk.COOLDOWN.clear()
                failed = subprocess.CompletedProcess([], rc, 'null\n', msg + ' test-only')
                with patch.object(subprocess, 'run', return_value=failed), self.assertRaises(pirten.ClientFailure) as err:
                    self.ask()('hostname')
                self.assertEqual(desk.fail_reason(err.exception), '编程客户端：' + reason)
                self.assertNotIn('test-only', str(err.exception))
                self.assertNotIsInstance(err.exception, pirten.CheckedBeforeDisconnect)

    def test_client_error_never_recovers_blocked_or_unidentified_projects(self):
        cid = 'A12.claim_2'
        os.environ['PIRTEN_PROJECT'] = 'equiv:fixture:v1'
        started = json.dumps(dict(type='thread.started', thread_id=THREAD))
        conflict = json.dumps(dict(type='thread.started', thread_id=THREAD.replace('a', '1')))

        def bridge(env, timeout, target, **kw):
            kw['on_verified']('private-candidate')
            return nullcontext(('# test', {}))

        for events, error in [('', 'stream disconnected'), (started + '\n' + conflict, 'stream disconnected'),
                              (started, 'HTTP 401'), (started, '500 HTTP 402'), (started, '403'),
                              (started, 'HTTP 400'), (started, 'HTTP 429 daily quota')]:
            with self.subTest(error=error), pirten.coding_batch(), patch.object(pirten_lean, 'session', side_effect=bridge):
                desk.reset_providers()
                ask, = pirten.coding_asks([lambda p: desk.call('pirten', p)], 'equiv', 'fixture', 'v1', target=cid)
                failed = subprocess.CompletedProcess([], 1, events, error + ' test-only')
                with patch.object(subprocess, 'run', return_value=failed), self.assertRaises(RuntimeError) as err:
                    ask('p')
                self.assertNotIsInstance(err.exception, pirten.CheckedBeforeDisconnect)
                self.assertNotIn('test-only', str(err.exception))
                self.assertNotIn('private-candidate', str(err.exception))
                if '429' in error:
                    self.assertIsInstance(err.exception, pirten.RateLimited)
                    self.assertGreater(desk.PIRTEN_BACKOFF.until, time.time())
                if any(code in error for code in ('401', '402', '403')):
                    self.assertIn('pirten', desk.DEAD)

    def _checkpoint_case(self):
        cid = 'A12.claim_2'
        s = dict(claims={cid: dict(paper='fixture', form='A12')},
                 forms={'A12': dict(version='v1'), 'A12s2': {}})
        os.environ['PIRTEN_PROJECT'] = 'equiv:fixture:v1'
        proof = 'import Audit.A12\nimport Audit.A12s2\ntheorem solution : True := trivial'

        def bridge(env, timeout, target, **kw):
            self.assertEqual(target, cid)
            kw['on_verified'](proof)
            return nullcontext(('# test', {}))

        def attempt(check):
            with patch.object(desk, 'llm_equiv', return_value=True), \
                    patch.object(desk, '_lean_statements', return_value=''), \
                    patch.object(desk.lean_check, 'module_path', return_value=Path('absent')), \
                    patch.object(pirten_lean, 'session', side_effect=bridge):
                return desk._run_equiv(s, cid, 'A12s2', desk.equiv_chain(None), '', check)

        return cid, proof, attempt

    def test_disconnect_with_verified_code_rechecks_the_same_pair_once(self):
        _, proof, attempt = self._checkpoint_case()
        started = json.dumps(dict(type='thread.started', thread_id=THREAD))
        lost = subprocess.CompletedProcess([], 1, started, 'stream disconnected test-only')

        for final in (dict(ok=True), dict(ok=True, fault=True), dict(ok=True, errors=['bad']), dict(ok=False)):
            with self.subTest(final=final), pirten.coding_batch(), patch.object(subprocess, 'run', return_value=lost) as cli:
                desk.reset_providers()
                check = Mock(return_value=final)
                out = attempt(check)
                cli.assert_called_once()
                check.assert_called_once_with('12s2', 'Audit.A12.claim_2 ↔ Audit.A12s2.claim_1', proof,
                                              ['Audit.A12', 'Audit.A12s2'])
                self.assertEqual(bool(out.get('recovered')), final == dict(ok=True))
                self.assertEqual(out['ok'], final == dict(ok=True))
                self.assertNotIn('test-only', str(out))
        self.assertEqual(desk.CALLS['pirten_failed'], 4)
        self.assertEqual(desk.CALLS['pirten_recovered'], 1)
        self.assertNotIn('pirten', desk.CALLS)

    def test_proof_checkpoint_requires_new_check_and_is_not_a_cli_success(self):
        cid, proof, attempt = self._checkpoint_case()

        check = Mock(return_value=dict(ok=True))
        with patch.object(subprocess, 'run', side_effect=subprocess.TimeoutExpired('codex', 900)) as cli:
            out = attempt(check)
            cli.assert_called_once()
        check.assert_called_once_with('12s2', 'Audit.A12.claim_2 ↔ Audit.A12s2.claim_1', proof,
                                      ['Audit.A12', 'Audit.A12s2'])
        self.assertEqual(out['source'], proof)
        self.assertTrue(out['ok'] and out['recovered'])
        self.assertEqual(desk.CALLS['pirten_failed'], 1)
        self.assertEqual(desk.CALLS['pirten_recovered'], 1)
        self.assertNotIn('pirten', desk.CALLS)
        check.reset_mock()
        check.return_value = dict(ok=False)
        with patch.object(pirten, 'complete', side_effect=pirten.CheckedBeforeTimeout(cid, proof)):
            self.assertFalse(attempt(check)['ok'])
            check.assert_called_once()
        with patch.object(pirten, 'complete', side_effect=pirten.CheckedBeforeTimeout('A12.claim_3', proof)):
            self.assertFalse(attempt(check)['ok'])
            check.assert_called_once()
        self.assertEqual(desk.CALLS['pirten_recovered'], 1)

    def test_cooldown_waits_once_and_preserves_round_deadline(self):
        desk.DEAD.update({'free', 'backup', 'backup_alt', 'strong', 'peer'})
        desk.COOLDOWN['pirten'] = 120
        with patch.object(desk.time, 'time', return_value=100) as clock, \
                patch.object(desk.time, 'sleep', side_effect=lambda delay: setattr(clock, 'return_value', 100 + delay)) as wait, \
                patch.object(pirten, 'complete', return_value=('ok', {})) as cli:
            with patch.object(desk._TLS, 'deadline', 110, create=True):
                with self.assertRaises(TimeoutError):
                    self.ask(desk.chain(None)[0])('p')
                wait.assert_not_called()
                cli.assert_not_called()
            with patch.object(desk._TLS, 'deadline', 220, create=True):
                self.assertEqual(self.ask(desk.chain(None)[0])('p'), 'ok')
                wait.assert_called_once_with(20)
                self.assertEqual(cli.call_args.kwargs['timeout'], 100)

    def test_each_screen_survives_interruption(self):
        jobs = [dict(id=f'2601.0000{i}', issue=i) for i in range(5)]
        def interrupt(p, ask):
            if p['issue'] == 4:
                raise KeyboardInterrupt
            return dict(kind='screen', paper=p['id'])
        with tempfile.TemporaryDirectory() as out, patch.object(desk, 'screens', return_value=jobs), \
                patch.object(desk.lean_desk, 'state', return_value=dict(forms={}, claims={})), \
                patch.object(desk, 'usage', return_value=None), patch.object(desk, 'screen', side_effect=interrupt):
            with self.assertRaises(KeyboardInterrupt):
                desk.sweep(out, lane='fast', workers=1, ask=lambda p: '')
            data = json.loads((Path(out) / 'ai.json').read_text())
            self.assertTrue(data['partial'])
            self.assertEqual([x['issue'] for x in data['results']], [0, 1, 2, 3])

    def test_early_screen_not_repeated(self):
        jobs = [dict(id=f'2601.0000{i}', issue=i) for i in range(4)]
        with patch.object(desk, 'screens', return_value=jobs), \
                patch.object(desk.lean_desk, 'state', return_value=dict(forms={}, claims={})), \
                patch.object(desk, 'usage', return_value=None), \
                patch.object(desk, 'screen', side_effect=lambda p, ask: dict(kind='screen', paper=p['id'])) as fn:
            r = desk.sweep(None, lane='fast', ask=lambda p: '', limits={'screen': 3})
        self.assertEqual([x['issue'] for x in r['results']], [0, 1, 2])
        self.assertEqual(fn.call_count, 3)
