"""审核规则的单元测试：python3 -m unittest tools/test_ci.py"""
import io, json, os, sys, tempfile, unittest
from unittest import mock
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import ci  # noqa: E402
import desk  # noqa: E402
os.environ['DESK_NO_ARXIV'] = '1'   # 测试不连 arXiv


def sub(user, issue, *claims):
    return dict(paper='2501.00001', user=user, issue=issue, at='2026-12-01T00:00:00Z', status='needs_check', rerun_ok=True,
                claims=[dict(label=l, status=st, severity=sev) for l, st, sev in claims])


class Rules(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        ci.DATA = Path(self.tmp.name)

    def tearDown(self):
        self.tmp.cleanup()

    def run_refresh(self, *subs):
        ci.save('submissions.json', list(subs))
        ci.save('claims.json', {})
        return ci.refresh()

    def test_cached_label_parsing_uses_text_only(self):
        self.assertEqual(ci.norm(['Test']), "['test']")
        self.assertIsNone(ci._head({}))
        self.assertEqual(ci.norm(None), '')
        self.assertTrue(ci.states_result('Theorem 4.1(i)', 'PDF p. 8, Theorem 4.1(i)'))
        self.assertFalse(ci.states_result('Theorem 4.1(i)', 'PDF p. 8, Theorem 4.1(ii)'))

    def test_labels_match_across_spellings(self):
        self.assertTrue(ci.same('Theorem 5.2', 'Thm 5.2 (proof)'))
        self.assertTrue(ci.same('Theorems 3.1 and 3.2', 'Theorem 3.2'))
        self.assertFalse(ci.same('Theorem 5.2 Case 1', 'Theorem 1'))
        self.assertFalse(ci.same('Lemma 2', 'Theorem 2'))

    def test_label_subitem_lists_and_ranges(self):
        # 列举、区间写法的每个子项都要认，不能只认第一个。
        for a, b in [('Theorem 1 (i)-(iii)', 'Theorem 1(ii)'), ('Theorem 1(i),(ii)', 'Theorem 1(ii)'),
                     ('Theorem 1 (i-iii)', 'Theorem 1(ii)'), ('Theorem 1(a) and 3', 'Theorem 3'),
                     ('Theorem 1.2 (1)', 'Theorem 1.2 (a)')]:   # 数字对字母：风格不同只按编号比
            self.assertTrue(ci.same(a, b), (a, b))
            self.assertEqual(ci.same(a, b), desk._same_label(a, b), (a, b))
        for a, b in [('Theorem 1(i),(ii)', 'Theorem 1(iii)'), ('Lemma 2.4 (ii)', 'Lemma 2.4 (iii)'),
                     ('Theorem 2(1), r=3', 'Theorem 1'), ('Theorem 4 (2)', 'Theorem 2'), ('Theorem 2.1', 'Theorem 2.10')]:
            self.assertFalse(ci.same(a, b), (a, b))   # 后两条：子项编号不能当成主编号，主定理分不再误发
            self.assertEqual(ci.same(a, b), desk._same_label(a, b), (a, b))

    def test_milder_severity_wins(self):
        self.assertEqual(ci.milder('实质性', '轻微'), '轻微')
        self.assertEqual(ci.milder('实质性', ''), '笔误')

    def test_no_fail_is_accepted(self):
        subs, claims = self.run_refresh(sub('a', 1, ('Theorem 1', 'pass', '无')))
        self.assertEqual((subs[0]['status'], subs[0]['points']), ('accepted', 1))
        self.assertEqual(claims['2501.00001']['status'], 'done')

    def test_single_fail_waits_for_second_person(self):
        with mock.patch.object(ci, 'CROSS_CHECK_OPEN', True):   # 停收前的规则
            subs, claims = self.run_refresh(sub('a', 1, ('Theorem 1', 'fail', '实质性')))
        self.assertEqual((subs[0]['status'], subs[0]['points']), ('needs_check', 1))
        self.assertEqual(claims['2501.00001']['check'], ['Theorem 1'])

    def test_stopped_cross_check_closes_paper(self):
        # Python 停收后没人能交叉复核：直接结案，单人 fail 不确认，分数不变
        subs, claims = self.run_refresh(sub('a', 1, ('Theorem 1', 'fail', '实质性')))
        self.assertEqual((subs[0]['status'], subs[0]['points'], subs[0]['unconfirmed']), ('accepted', 1, ['Theorem 1']))
        self.assertEqual(claims['2501.00001']['status'], 'done')

    def test_two_people_confirm(self):
        subs, claims = self.run_refresh(sub('a', 1, ('Theorem 1', 'fail', '实质性')), sub('b', 2, ('Thm 1', 'fail', '轻微')))
        self.assertEqual([(s['status'], s['points']) for s in subs], [('accepted', 3), ('accepted', 3)])
        self.assertEqual(claims['2501.00001']['status'], 'done')

    def test_full_paper_leaves_lone_fail_unconfirmed(self):
        subs, claims = self.run_refresh(sub('a', 1, ('Theorem 1', 'fail', '实质性')), sub('b', 2, ('Theorem 1', 'pass', '无')),
                                        sub('c', 3, ('Theorem 1', 'pass', '无')))
        self.assertEqual((subs[0]['status'], subs[0]['points'], subs[0]['unconfirmed']), ('accepted', 1, ['Theorem 1']))
        self.assertEqual(claims['2501.00001']['status'], 'done')

    def test_override(self):
        a = sub('a', 1, ('Theorem 1', 'fail', '实质性'))
        a['override'] = ['Theorem 1']
        subs, _ = self.run_refresh(a)
        self.assertEqual((subs[0]['status'], subs[0]['points']), ('accepted', 10))
        a['override'] = 'reject'
        subs, claims = self.run_refresh(a)
        self.assertEqual((subs[0]['status'], subs[0]['points']), ('rejected', 0))
        self.assertNotIn('2501.00001', claims)


    def test_bounty_multiplies_confirmed_points_only(self):
        ci.save('tasks.json', [dict(id='2501.00001', citations=120)])
        subs, _ = self.run_refresh(sub('a', 1, ('Theorem 1', 'fail', '实质性')), sub('b', 2, ('Theorem 1', 'fail', '轻微')))
        self.assertEqual([s['points'] for s in subs], [9, 9])  # 轻微 3 分 × 3 倍
        ci.save('tasks.json', [dict(id='2501.00001', citations=60)])
        subs, _ = self.run_refresh(sub('a', 1, ('Theorem 1', 'pass', '无')))
        self.assertEqual(subs[0]['points'], 1)  # 没有确认问题：不乘
        self.assertEqual((ci.bounty(None), ci.bounty(49), ci.bounty(50), ci.bounty(100)), (1, 1, 2, 3))

    def test_recommender_scores_only_on_confirmed_substantive(self):
        ci.save('tasks.json', [dict(id='2501.00001', added_by='r')])
        self.run_refresh(sub('a', 1, ('Theorem 1', 'fail', '轻微')), sub('b', 2, ('Theorem 1', 'fail', '轻微')))
        self.assertNotIn('r', [b['user'] for b in ci.load('leaderboard.json', [])])
        self.run_refresh(sub('a', 1, ('Theorem 1', 'fail', '实质性')), sub('b', 2, ('Theorem 1', 'fail', '实质性')))
        r = next(b for b in ci.load('leaderboard.json', []) if b['user'] == 'r')
        self.assertEqual((r['points'], r['clue_points'], r['recommended']), (0, ci.OLD_RECOMMEND_POINTS, 1))  # Python 时期的分权重 0


    def test_lean_queue_merges_both_auditors_and_reads_lean_state(self):
        claim = lambda cid, label, status, user, **kw: dict(id=cid, paper='2501.00001', label=label, status=status, user=user, **kw)
        ci.save('lean.json', dict(forms={}, claims={
            'A1.claim_1': claim('A1.claim_1', 'Theorem 1 (main)', 'refuted', 'x', checked=dict(at='t'), plain='p',
                                equiv=[dict(other='A2.claim_1')]),
            'A2.claim_1': claim('A2.claim_1', 'Thm 1', 'frozen', 'y'),
            'A1.claim_3': claim('A1.claim_3', 'Lemma 3', 'proved', 'x'),
            'A1.claim_4': claim('A1.claim_4', 'Lemma 4', 'retired', 'x')}))
        self.run_refresh(sub('a', 1, ('Theorem 1', 'fail', '实质性'), ('Lemma 2', 'fail', '笔误'), ('Lemma 3', 'fail', '笔误'), ('Lemma 4', 'fail', '笔误')),
                         sub('b', 2, ('Thm 1', 'fail', '轻微'), ('Lemma 2', 'fail', '笔误'), ('Lemma 3', 'fail', '笔误'), ('Lemma 4', 'fail', '笔误')),
                         sub('c', 3, ('Theorem 1', 'pass', '无')))
        q = ci.load('lean_queue.json', [])
        self.assertEqual([(x['label'], x['severity'], x['users'], x['issues'], x['lean']['status']) for x in q],
                         [('Theorem 1', '轻微', ['a', 'b'], [1, 2], 'lean_confirmed'), ('Lemma 2', '笔误', ['a', 'b'], [1, 2], 'queued'),
                          ('Lemma 3', '笔误', ['a', 'b'], [1, 2], 'claim_holds'), ('Lemma 4', '笔误', ['a', 'b'], [1, 2], 'queued')])
        self.assertEqual(q[0]['lean']['names'], ['A1.claim_1', 'A2.claim_1'])


class Output(unittest.TestCase):
    def test_say_reconfigures_legacy_stdout_for_math_symbols(self):
        # Windows often starts Python with a code-page encoded stdout.  A real
        # TextIOWrapper makes sure this exercises the same reconfigure() path.
        raw = io.BytesIO()
        stream = io.TextIOWrapper(raw, encoding='ascii')
        with tempfile.TemporaryDirectory() as root:
            with mock.patch.object(ci, 'ROOT', Path(root)), mock.patch.object(sys, 'stdout', stream):
                ci.say('Lean 反例：¬ claim_1')
                stream.flush()
        self.assertIn('¬ claim_1', raw.getvalue().decode('utf-8'))
        stream.detach()


class LeadsReopen(unittest.TestCase):
    """Python 时期审完、但历史线索还没人形式化的论文重新开放领取；线索被形式化后自动关上。"""
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        ci.DATA = Path(self.tmp.name)
        ci.ROOT = Path(self.tmp.name)
        ci.save('tasks.json', [dict(id='2501.00001'), dict(id='2501.00002')])
        lead = lambda u, i, sev: sub(u, i, ('Theorem 1', 'fail', sev), ('Lemma 2', 'pass', '无'))
        ci.save('submissions.json', [lead('a', 1, '实质性'), lead('b', 2, '实质性'),
                                     dict(sub('c', 3, ('Theorem 9', 'pass', '无')), paper='2501.00002'),
                                     dict(sub('d', 4, ('Theorem 9', 'pass', '无')), paper='2501.00002')])
        ci.save('claims.json', {})

    def tearDown(self):
        self.tmp.cleanup()

    def claim(self, title, user='x'):
        with mock.patch.dict(os.environ, ISSUE_TITLE=title, ISSUE_USER=user, ISSUE_BODY='', ISSUE_NUMBER='9'):
            ci.claim()
        return (ci.ROOT / 'comment.md').read_text(encoding='utf-8')

    def test_done_paper_with_queued_leads_is_claimable_and_reply_is_lean(self):
        _, claims = ci.refresh()
        self.assertEqual(claims['2501.00001']['status'], 'done')
        self.assertEqual(claims['2501.00001']['leads'], [dict(label='Theorem 1', severity='实质性')])
        self.assertNotIn('leads', claims['2501.00002'])
        self.assertIn('已经审完', self.claim('claim 2501.00002'))
        msg = self.claim('claim 2501.00001')
        self.assertIn('Theorem 1（参与者标注：实质性）', msg)
        self.assertIn('desk.py formalise 2501.00001', msg)
        self.assertIn('"next": "python3 desk.py prompt 2501.00001 --json"', msg)
        self.assertNotIn('submit', msg)
        c = ci.load('claims.json', {})['2501.00001']
        self.assertEqual((c['status'], c['user'], c['lead_for']), ('claimed', 'x', [dict(label='Theorem 1', severity='实质性')]))

    def test_leads_close_once_formalised(self):
        ci.save('lean.json', dict(forms={}, claims={'A1.claim_1': dict(id='A1.claim_1', paper='2501.00001', label='Thm 1',
                                                                          status='pending', user='y')}))
        _, claims = ci.refresh()
        self.assertNotIn('leads', claims['2501.00001'])
        self.assertIn('已经审完', self.claim('claim 2501.00001'))

    def test_lead_rank(self):
        self.assertEqual([ci.lead_rank(c) for c in (dict(leads=[dict(severity='笔误'), dict(severity='实质性')]),
                                                    dict(leads=[dict(severity='笔误')]), dict(leads=[]), None)], [0, 1, 2, 2])

    def test_topic_of_fallback_supports_8_directions(self):
        self.assertEqual(ci.topic_of('Deep Learning with Differential Privacy'), 'ai')
        self.assertEqual(ci.topic_of('Optimal Auction Design'), 'econ')
        self.assertEqual(ci.topic_of('Elementary gates for quantum computation'), 'code')
        self.assertEqual(ci.topic_of('Boolean functions with low differential uniformity'), 'code')   # 序列并进编码
        self.assertEqual(ci.topic_of('Ramsey numbers of cycles'), 'graph')
        self.assertEqual(ci.topic_of('Small gaps between primes'), 'nt')
        self.assertEqual(ci.topic_of('Fast algorithms for communication complexity'), 'alg')


class Add(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        ci.DATA = Path(self.tmp.name)
        ci.ROOT = Path(self.tmp.name)
        ci.save('tasks.json', [dict(id='2501.00001', topic='nt')])
        ci.save('papers.json', [dict(id='2501.00002')])
        ci.save('submissions.json', [])
        ci.save('directions.json', [dict(id='nt', open=1), dict(id='code', open=0)])
        ci.save('overview.json', dict(open_tasks=1))
        self.meta = mock.patch.object(ci, 'arxiv_meta', return_value=dict(title='Cyclic codes over F_q', field='cs.IT', year=2025))
        self.dm = mock.patch.object(ci, 'in_deepmind', return_value=False)
        self.cit = mock.patch.object(ci, 'citations_of', return_value=150)
        for m in (self.meta, self.dm, self.cit):
            m.start(); self.addCleanup(m.stop)

    def tearDown(self):
        self.tmp.cleanup()

    def add(self, title, user='u', body='表 2 可疑'):
        with mock.patch.dict(os.environ, ISSUE_TITLE=title, ISSUE_USER=user, ISSUE_BODY=body, ISSUE_NUMBER='9'):
            ci.add()
        return (ci.ROOT / 'comment.md').read_text(encoding='utf-8')

    def test_correct_only_original_pending_note_once(self):
        original = dict(issue=10481, id='1310.0425', user='lizaixi01', status='pending', at='2026-12-28T02:13:57Z',
                        note='请审 v2 的 thm:int_manifold。按文中完备无边界子流形的维数、体积、截面曲率与单射半径限制定义候选类。核实独立样本量达到含 U_int 和四次对数的指定阈值时，经验风险极小化解的总体风险与该类最优下确界之差小于 ε 的概率大于 1−δ。')
        other = [dict(original, **change) for change in
                 (dict(issue=10480), dict(user='someone'), dict(status='accepted'), dict(status='rejected'),
                  dict(id='1310.0426'), dict(note='updated by author'))]
        ci.save('proposals.json', other + [original])
        ci.correct_pending_note()
        rows = ci.load('proposals.json', [])
        self.assertEqual(rows[:-1], other)
        self.assertIn('thm:ext_manifold', rows[-1]['note'])
        self.assertEqual(dict(rows[-1], note=original['note']), original)
        with mock.patch.object(ci, 'save') as save:
            ci.correct_pending_note()
            save.assert_not_called()

    @staticmethod
    def atom(*ids):
        entries = ''.join(f'''<entry><id>http://arxiv.org/abs/{i}v2</id>
             <title>Study &amp; {i}</title><published>2017-03-04T08:00:00Z</published>
             <summary>Full text of abstract {i}</summary>
             <arxiv:primary_category term="math.CO"/></entry>''' for i in ids)
        return (200, '<feed xmlns="http://www.w3.org/2005/Atom" xmlns:arxiv="http://arxiv.org/schemas/atom">'
                     f'<totalResults>{len(ids)}</totalResults>{entries}</feed>')

    def test_arxiv_busy_keeps_ticket_and_batches_by_id(self):
        self.meta.stop()
        with mock.patch.object(ci, '_get', return_value=(429, '')) as get:
            self.assertIn('"screen": "waiting_metadata"', self.add('add 2501.00009', body='check claim 2'))
            self.assertIn('"reason": "duplicate"', self.add('add 2501.00009'))
            with mock.patch.dict(os.environ, ISSUE_TITLE='add 2501.00010', ISSUE_USER='v',
                                 ISSUE_BODY='second', ISSUE_NUMBER='10'):
                ci.add()
            ci.retry_arxiv()
            ci.retry_dois()
            self.assertEqual(get.call_count, 1)
        before = ci.load('proposals.json', [])
        self.assertEqual([p['issue'] for p in before], [9, 10])
        self.assertEqual(before[0]['metadata_retry_at'], before[1]['metadata_retry_at'])
        with mock.patch.object(ci, 'now', return_value=before[0]['metadata_retry_at']), \
                mock.patch.object(ci, '_get', return_value=self.atom('2501.00010', '2501.00009')) as get:
            ci.retry_arxiv()
            ci.retry_arxiv()
            get.assert_called_once_with(ci.ARXIV_API + '2501.00009,2501.00010&max_results=2')
        rows = ci.load('proposals.json', [])
        for old, new in zip(before, rows, strict=True):
            for key in ('issue', 'id', 'user', 'at', 'note'):
                self.assertEqual(old[key], new[key])
            self.assertEqual(new['title'], 'Study & ' + old['id'])
            self.assertEqual((new['field'], new['year'], new['status']), ('math.CO', 2017, 'pending'))
            self.assertNotIn('metadata_retry_at', new)
        self.assertEqual(len(ci.load('tasks.json', [])), 1)

    def test_arxiv_partial_batch_rechecks_missing_and_keeps_doi_separate(self):
        def stub(i):
            return dict(id=i, title='', status='waiting_metadata', at=ci.now(), metadata_retry_at=ci.now())
        doi = dict(id='doi:10.1234/example', status='waiting_metadata', at=ci.now())
        ci.save('proposals.json', [stub('2501.00009'), doi, stub('2501.00010')])
        with mock.patch.object(ci, '_get', return_value=self.atom('2501.00010')), \
                mock.patch.object(ci, 'in_deepmind', return_value=True):
            ci.retry_arxiv()
        left, untouched, rejected = ci.load('proposals.json', [])
        self.assertEqual(untouched, doi)
        self.assertEqual((rejected['status'], rejected['reason']), ('rejected', 'deepmind'))
        self.assertEqual(left['status'], 'waiting_metadata')
        with mock.patch.object(ci, 'now', return_value=left['metadata_retry_at']), \
                mock.patch.object(ci, '_get', return_value=self.atom()) as get:
            ci.retry_arxiv()
            get.assert_called_once_with(ci.ARXIV_API + '2501.00009&max_results=1')
        self.assertEqual(ci.load('proposals.json', [])[0]['reason'], 'not_found')

    def test_arxiv_outage_retries_without_approving_or_replacing_rows(self):
        self.meta.stop()
        with mock.patch.object(ci, '_get', return_value=(0, 'timeout')):
            self.assertIn('合批补取', self.add('add 2501.00009'))
        for answer in ((429, ''), (503, ''), (200, '<html>oops</html>'), (200, '<feed>'), self.atom('2501.00012')):
            with self.subTest(answer=answer[0]):
                p, = ci.load('proposals.json', [])
                p['metadata_retry_at'] = '2000-01-01T00:00:00Z'
                ci.save('proposals.json', [p])
                with mock.patch.object(ci, '_get', return_value=answer) as get:
                    ci.retry_arxiv()
                    ci.retry_arxiv()
                    self.assertEqual(get.call_count, 1)
                fresh, = ci.load('proposals.json', [])
                self.assertGreater(fresh['metadata_retry_at'], ci.now())
                self.assertEqual(fresh['status'], 'waiting_metadata')
        ci.save('tasks.json', [dict(id='2501.00009', topic='nt')])
        with mock.patch.object(ci, 'now', return_value=fresh['metadata_retry_at']), \
                mock.patch.object(ci, '_get', return_value=self.atom('2501.00009')):
            ci.retry_arxiv()
        self.assertEqual(ci.load('proposals.json', [])[0]['reason'], 'duplicate')

    def test_new_paper_waits_in_proposals_not_in_pool(self):
        msg = self.add('add 2501.00009', body='高照省老师的论文，表 2 可疑')
        self.assertEqual(len(ci.load('tasks.json', [])), 1)          # 没进待领池
        p = ci.load('proposals.json', [])[0]
        self.assertEqual((p['id'], p['status'], p['topic'], p['user'], p['issue']), ('2501.00009', 'pending', 'code', 'u', 9))
        self.assertIn('"screen": "pending"', msg)
        self.assertTrue((ci.ROOT / 'comment.quiet').exists())

    def test_rejections_carry_reason(self):
        duplicate = self.add('add 2501.00001')
        self.assertIn('"reason": "duplicate"', duplicate)
        self.assertNotIn('可以直接领取', duplicate)
        self.assertIn('python3 desk.py tasks --search 2501.00001 --json', duplicate)
        self.assertIn('"reason": "audited"', self.add('add 2501.00002'))
        with mock.patch.object(ci, 'in_deepmind', return_value=True):
            self.assertIn('"reason": "deepmind"', self.add('add 2501.00003'))
        self.assertIn('"reason": "bad_id"', self.add('add something'))
        with mock.patch.object(ci, 'arxiv_meta', return_value=None):
            self.assertIn('"reason": "not_found"', self.add('add 2501.00005'))
        with mock.patch.object(ci, 'arxiv_meta', side_effect=RuntimeError('arXiv 暂时连不上（503）')):
            self.assertIn('"status": "fault"', self.add('add 2501.00006'))
        self.assertEqual(ci.load('proposals.json', []), [])

    def test_any_arxiv_category_goes_to_screening(self):
        """不按 arXiv 主分类拦（docs/DOI_PAPERS.md）：由审计台 AI 判断主结论是不是数学命题。"""
        with mock.patch.object(ci, 'arxiv_meta', return_value=dict(title='Beam propagation', field='physics.optics', year=2025)):
            msg = self.add('add 2501.00004')
        self.assertIn('"status": "ok"', msg)
        self.assertEqual(ci.load('proposals.json', [])[0]['topic'], 'phys')   # 先按分类归物理与工程，AI 筛选时再定

    def doi(self, title, meta, pdf=('https://example.org/a.pdf', 'abc')):
        if meta is not None:
            meta = dict(dict(doi=ci.paper_id(title), source='journal', type='article'), **meta)
        with mock.patch.object(ci, 'doi_meta', return_value=meta), mock.patch.object(ci, 'open_pdf', return_value=pdf):
            return self.add(title)

    def test_doi_uses_canonical_form_and_rejects_self_posted(self):
        """防刷（docs/DOI_PAPERS.md）：同一 DOI 换写法不算新论文；预印本库、数据仓储的 DOI 谁都能上传，不收。"""
        meta = dict(title='Cassegrain antenna efficiency', year=2016, field='Physics', abstract='', arxiv=None, pdfs=['u'])
        self.doi('add 10.5277/oa160312', meta)
        self.assertIn('正在等审计台 AI', self.doi('add 10.5277/oa160312/', dict(meta, doi='doi:10.5277/oa160312')))
        for doi, extra in (('10.5281/zenodo.123', {}), ('10.1364/opticaopen.1', dict(source='repository')),
                           ('10.9999/x.1', dict(type='preprint'))):
            self.assertIn('"reason": "not_published"', self.doi('add ' + doi, dict(meta, title='Other ' + doi, **extra)))

    def test_same_title_under_another_id_is_a_duplicate(self):
        ci.save('tasks.json', [dict(id='2501.00001', topic='nt', title='Ramsey numbers of cycles versus general graphs')])
        meta = dict(title='Ramsey Numbers of Cycles versus General Graphs.', year=2024, field='Mathematics', abstract='',
                    arxiv=None, pdfs=['u'])
        self.assertIn('已经以 `2501.00001` 收录过了', self.doi('add 10.1000/ramsey', meta))
        with mock.patch.object(ci, 'arxiv_meta', return_value=dict(title='Cyclic codes', field='cs.IT', year=2025,
                                                                    doi='doi:10.5277/oa160312')):
            ci.save('tasks.json', [dict(id='doi:10.5277/oa160312', topic='nt')])
            self.assertIn('"reason": "duplicate"', self.add('add 2501.00008'))   # arXiv 上写的正式版 DOI 已收录

    def test_doi_paper_with_open_pdf(self):
        meta = dict(title='Cassegrain antenna', year=2016, field='Physics and Astronomy', abstract='We derive …',
                    arxiv=None, pdfs=['https://example.org/a.pdf'])
        msg = self.doi('add https://doi.org/10.5277/OA160312', meta)
        self.assertIn('"paper": "doi:10.5277/oa160312"', msg)
        p = ci.load('proposals.json', [])[0]
        self.assertEqual((p['id'], p['doi'], p['pdf'], p['pdf_sha256'], p['version']),
                         ('doi:10.5277/oa160312', '10.5277/oa160312', 'https://example.org/a.pdf', 'abc', 'published'))
        self.assertIn('正在等审计台 AI', self.doi('add doi:10.5277/oa160312', meta))   # 大小写、前缀不同也算同一篇

    def test_doi_paper_without_open_pdf_or_unknown(self):
        meta = dict(title='Paywalled', year=2020, field='Engineering', abstract='', arxiv=None, pdfs=[])
        self.assertIn('"screen": "waiting_pdf"', self.doi('add 10.1364/oe.388832', meta, pdf=None))
        self.assertIn('"reason": "duplicate"', self.doi('add https://doi.org/10.1364/OE.388832', meta))
        p, = ci.load('proposals.json', [])
        self.assertEqual((p['status'], p['issue'], p['note']), ('waiting_pdf', 9, '表 2 可疑'))
        self.assertNotIn('pdf_sha256', p)
        self.assertNotIn(p['id'], [t['id'] for t in ci.load('tasks.json', [])])
        with mock.patch.object(ci, 'MAX_ADDS_PER_DAY', 1):
            self.assertIn('"reason": "limit"', self.add('add 2501.00009'))
        self.assertIn('"reason": "not_found"', self.doi('add 10.1364/oe.000000', None))
        with mock.patch.object(ci, 'doi_meta', side_effect=RuntimeError('OpenAlex 暂时连不上（503）')):
            self.assertIn('"status": "fault"', self.add('add 10.1364/oe.000000'))
        self.assertEqual(ci.load('proposals.json', []), [p])

    def test_retry_keeps_one_record_and_only_promotes_real_pdf(self):
        import ai_desk
        meta = dict(title='An optical system', doi='doi:10.5277/oa160312', field='Physics', year=2016,
                    pdfs=['https://example.org/a.pdf'])
        self.doi('add 10.5277/oa160312', meta, pdf=None)
        before, = ci.load('proposals.json', [])
        with mock.patch.object(ci, 'openalex_meta', return_value=meta), \
                mock.patch.object(ci, '_get_bytes', side_effect=[(403, b''), (200, b'<html>'), (200, b'%PDF-1.7')]) as get:
            for _ in range(2):
                ci.retry_dois()
                self.assertEqual(ai_desk.screens(), [])
            ci.retry_dois()
            ci.retry_dois()
        self.assertEqual(get.call_count, 3)
        p, = ci.load('proposals.json', [])
        self.assertEqual(ai_desk.screens(), [p])
        self.assertEqual((p['status'], p['pdf'], len(p['pdf_sha256'])), ('pending', meta['pdfs'][0], 64))
        for key in ('user', 'issue', 'at', 'note'):
            self.assertEqual(p[key], before[key])

    def test_retry_is_bounded_and_rechecks_sources(self):
        self.doi('add 10.5277/oa160312', dict(title='Solar', year=2016, field='Physics', pdfs=[]), pdf=None)
        self.doi('add 10.5277/oa140303', dict(title='Fiber', year=2014, field='Physics', pdfs=[]), pdf=None)
        with mock.patch.object(ci, 'now', return_value='2035-01-01T00:00:00Z'), \
                mock.patch.object(ci, 'openalex_meta', side_effect=[RuntimeError('offline'),
                                  dict(doi='doi:10.5277/oa140303', type='preprint')]) as fetch:
            ci.retry_dois(limit=1)
            ci.retry_dois(limit=1)
        self.assertEqual([c.args[0] for c in fetch.call_args_list], ['doi:10.5277/oa160312', 'doi:10.5277/oa140303'])
        one, two = ci.load('proposals.json', [])
        self.assertEqual((one['status'], two['reason']), ('waiting_pdf', 'not_published'))
        with mock.patch.object(ci, 'openalex_meta', return_value=dict(doi=one['id'], arxiv='2501.00007')):
            ci.retry_dois()
        a = ci.load('proposals.json', [])[0]
        self.assertEqual((a['id'], a['status']), ('2501.00007', 'pending'))
        self.assertNotIn('version', a)
        self.assertNotIn('doi', a)

    def test_verified_doi_without_openalex(self):
        ref = '10.5277/oa160312'
        cr = dict(message=dict(DOI=ref.upper(), title=['Solar'], type='journal-article'))
        handle = dict(responseCode=1, handle=ref)
        with mock.patch.object(ci, '_get', side_effect=[(503, ''), (200, json.dumps(cr))]):
            self.assertIn('"screen": "waiting_pdf"', self.add('add ' + ref))
        ci.save('proposals.json', [])
        with mock.patch.object(ci, '_get', side_effect=[(404, ''), (404, ''), (200, json.dumps(handle))]):
            self.assertIn('"screen": "waiting_metadata"', self.add('add ' + ref))
        with mock.patch.object(ci, '_get', side_effect=[(404, ''), (200, json.dumps(cr)), (200, json.dumps(handle))]):
            self.assertIn('"status": "fault"', self.add('add 10.5277/different'))
        self.assertEqual(len(ci.load('proposals.json', [])), 1)

    def test_doi_with_arxiv_version_uses_arxiv_id(self):
        meta = dict(title='Codes', year=2025, field='Mathematics', abstract='', arxiv='2501.00001', pdfs=[])
        self.assertIn('"reason": "duplicate"', self.doi('add 10.1000/codes', meta))   # 2501.00001 已在论文池
        meta['arxiv'] = '2501.00007'
        msg = self.doi('add 10.1000/codes2', meta)
        self.assertIn('按 arXiv 编号 `2501.00007` 登记', msg)
        p = ci.load('proposals.json', [])[0]
        self.assertEqual(p['id'], '2501.00007')
        self.assertNotIn('pdf', p)

    def test_recommend_limit_resets_at_beijing_midnight(self):
        self.assertEqual(ci.beijing_time('2026-12-20T18:44:00Z'), '2026-12-21 02:44')
        with mock.patch.object(ci, 'MAX_ADDS_PER_DAY', 1), mock.patch.object(ci, 'now') as clock:
            clock.return_value = '2026-12-20T15:59:59Z'
            self.assertIn('"status": "ok"', self.add('add 2501.00009'))
            clock.return_value = '2026-12-20T16:00:00Z'
            self.assertIn('"status": "ok"', self.add('add 2501.00010'))
            clock.return_value = '2026-12-21T00:00:00Z'
            self.assertIn('"reason": "limit"', self.add('add 2501.00011'))

    def test_pending_proposal_is_a_duplicate_and_daily_limit(self):
        self.add('add 2501.00009')
        self.assertIn('正在等审计台 AI', self.add('add 2501.00009', user='v'))
        with mock.patch.object(ci, 'MAX_ADDS_PER_DAY', 2):
            self.add('add 2501.00010')
            self.assertIn('"reason": "limit"', self.add('add 2501.00011'))
            self.assertIn('"status": "ok"', self.add('add 2501.00011', user='v'))

    def test_owner_bypasses_only_daily_limit(self):
        with mock.patch.object(ci, 'MAX_ADDS_PER_DAY', 1), mock.patch.dict(
                os.environ, ISSUE_USER_ID='12345', REPO_OWNER_ID='12345'):
            self.assertIn('"status": "ok"', self.add('add 2501.00009'))
            self.assertIn('"status": "ok"', self.add('add 2501.00010'))
            self.assertIn('"reason": "duplicate"', self.add('add 2501.00009'))
            self.assertIn('"reason": "audited"', self.add('add 2501.00002'))
            with mock.patch.object(ci, 'in_deepmind', return_value=True):
                self.assertIn('"reason": "deepmind"', self.add('add 2501.00011'))
        self.assertEqual([(p['id'], p['status']) for p in ci.load('proposals.json', [])],
                         [('2501.00009', 'pending'), ('2501.00010', 'pending')])

    def test_daily_limit_needs_both_github_ids(self):
        self.add('add 2501.00009')
        for author, owner in [('123', '456'), ('', ''), ('123', ''), ('', '123'),
                              ('0', '0'), ('null', 'null'), ('1e2', '1e2')]:
            with self.subTest(author=author, owner=owner), mock.patch.object(ci, 'MAX_ADDS_PER_DAY', 1), \
                    mock.patch.dict(os.environ, ISSUE_USER_ID=author, REPO_OWNER_ID=owner, GITHUB_ACTOR='u'):
                self.assertIn('"reason": "limit"', self.add('add 2501.00010', body='REPO_OWNER_ID=123'))


class Hollow(unittest.TestCase):
    def test_template_and_literal_compare_are_hollow(self):
        self.assertTrue(ci.hollow("print('CHECK pass ...')"))
        self.assertTrue(ci.hollow("assert r'L^3' != r'L^2'\nprint('CHECK fail x')"))

    def test_real_arithmetic_is_not_hollow(self):
        self.assertFalse(ci.hollow("s = 1 + 2\nprint('CHECK pass', s)"))
        self.assertFalse(ci.hollow("from fractions import Fraction as F\nassert F(1, 2) * 2 == 1\nprint('CHECK pass')"))



class BigSubmission(unittest.TestCase):
    """正文放不下（超过 65536 字）时，JSON 可以作为附件或放在自己的 Gist。"""
    J = '{"claims": [{"label": "T1", "status": "pass"}]}'

    def test_code_block_attachment_and_gist(self):
        urls = []
        def fetch(url):
            urls.append(url)
            if 'api.github.com/gists' in url:
                return json.dumps({'files': {'a.md': {'filename': 'a.md', 'content': 'x'},
                                             'r.json': {'filename': 'r.json', 'content': '', 'truncated': True, 'raw_url': 'RAW'}}})
            return self.J
        self.assertEqual(ci.extract('```json\n' + self.J + '\n```', 'u', fetch)['claims'][0]['label'], 'T1')
        ci.extract('见附件 [r.json](https://github.com/user-attachments/files/123/r.json)', 'u', fetch)
        ci.extract('https://gist.github.com/Alice/0123456789abcdef0123', 'alice', fetch)
        self.assertEqual(urls, ['https://github.com/user-attachments/files/123/r.json',
                                'https://api.github.com/gists/0123456789abcdef0123', 'RAW'])

    def test_attachment_beats_template_block_and_skips_lean_files(self):
        """网页模板的示例代码块没删、同时拖了 .lean.txt 和 .json 附件：取 .json 附件。"""
        body = ('[claims.lean.json](https://github.com/user-attachments/files/9/claims.lean.json)\n'
                '[m.json](https://github.com/user-attachments/files/8/m.json)\n'
                '```json\n{"claims": []}\n```\n')
        urls = []
        ci.extract(body, 'u', lambda u: urls.append(u) or self.J)
        self.assertEqual(urls, ['https://github.com/user-attachments/files/8/m.json'])

    def test_rejects_other_peoples_gist_and_wrong_types(self):
        with self.assertRaisesRegex(ValueError, '自己的账号'):
            ci.extract('https://gist.github.com/bob/0123456789abcdef0123', 'alice', lambda u: self.J)
        with self.assertRaisesRegex(ValueError, '.json 或 .txt'):
            ci.extract('https://github.com/user-attachments/files/1/x.zip', 'a', lambda u: self.J)
        with self.assertRaisesRegex(ValueError, '没有'):
            ci.extract('nothing here', 'a', lambda u: self.J)


class FetchText(unittest.TestCase):
    def test_cached_and_gist_falls_back_to_git_when_rate_limited(self):
        import urllib.error
        seen = []

        class Resp:
            def __enter__(self): return self
            def __exit__(self, *a): return False
            def read(self, n): return b'{"ok": 1}'

        def fake_open(req, timeout=None):
            seen.append((req.full_url, req.get_header('Authorization')))
            if 'gists/' in req.full_url:
                raise urllib.error.HTTPError(req.full_url, 403, 'rate limit exceeded', {}, None)
            return Resp()
        ci._FETCHED.clear()
        with mock.patch('urllib.request.urlopen', fake_open), mock.patch.dict(os.environ, {'GH_TOKEN': 't0k'}), \
                mock.patch.object(ci, '_gist_by_git', return_value='{"files": {}}') as by_git:
            ci._fetch_text('https://github.com/user-attachments/files/1/a.json')
            ci._fetch_text('https://github.com/user-attachments/files/1/a.json')     # 第二次走缓存
            self.assertEqual(ci._fetch_text('https://api.github.com/gists/0123456789abcdef0123'), '{"files": {}}')
            by_git.assert_called_once_with('0123456789abcdef0123')
        self.assertEqual(len(seen), 2)
        self.assertTrue(all(auth is None for _, auth in seen))    # 不带 token（GITHUB_TOKEN 读不了 Gist）
        ci._FETCHED.clear()

    def test_gist_must_really_belong_to_user(self):
        """正文里的 Gist 链接路径写了本人的名字不算：API 返回的 owner 得真是本人。"""
        body = 'https://gist.github.com/alice/0123456789abcdef0123'
        api = 'https://api.github.com/gists/0123456789abcdef0123'
        def fetch(url):
            self.assertEqual(url, api)
            return json.dumps({'owner': {'login': 'mallory'},
                               'files': {'m.json': {'filename': 'm.json', 'content': '{}', 'truncated': False}}})
        with self.assertRaisesRegex(ValueError, '自己的账号'):
            ci.submission_text(body, 'alice', fetch)

    def test_lean_gist_must_really_belong_to_user(self):
        import lean_desk
        body = 'https://gist.github.com/alice/0123456789abcdef0123'
        api = 'https://api.github.com/gists/0123456789abcdef0123'
        def fetch(url):
            self.assertEqual(url, api)
            return json.dumps({'owner': {'login': 'mallory'},
                               'files': {'c.lean': {'filename': 'c.lean', 'content': 'import Mathlib', 'truncated': False}}})
        with self.assertRaisesRegex(ValueError, '自己的账号'):
            lean_desk.lean_text(body, 'alice', fetch)


class TwoTrack(unittest.TestCase):
    def test_board_adds_lean_credits_and_keeps_tracks_apart(self):
        subs = [dict(user='a', status='accepted', points=10, confirmed=[dict(severity='实质性')], paper='p')]
        credits = [dict(user='a', kind='formalise', points=5), dict(user='b', kind='refute', points=60),
                   dict(user='b', kind='prove', points=3, count=3), dict(user='c', kind='bogus', points=99)]
        b = {x['user']: x for x in ci.board(subs, credits=credits)}
        self.assertEqual((b['a']['points'], b['a']['clue_points'], b['a']['lean_points']), (5, 10, 5))
        self.assertEqual((b['b']['points'], b['b']['lean']), (63, {'refute': 1, 'prove': 3}))
        self.assertNotIn('c', b)
        self.assertEqual([x['user'] for x in ci.board(subs, credits=credits)], ['b', 'a'])

    def test_early_ai4math_credits_do_not_count(self):
        credits = [dict(user='m', kind='formalise', points=5, source='AI4math'), dict(user='m', kind='refute', points=60, source='AI4math'),
                   dict(user='m', kind='formalise', points=5, source='desk')]
        b = {x['user']: x for x in ci.board([], credits=credits)}['m']
        self.assertEqual((b['points'], b['lean_points'], b['early_points'], b['lean']), (5, 5, 65, {'formalise': 1}))



class PoolVersion(unittest.TestCase):
    def test_version_fallback_only_uses_matching_page(self):
        page = '<meta property="og:url" content="https://arxiv.org/abs/1607.03015v1" />'
        with mock.patch.dict(os.environ, DESK_NO_ARXIV=''), mock.patch.object(
                ci, '_get', side_effect=[(429, ''), (200, page), (200, '<feed/>'), (200, page)]) as get:
            self.assertEqual(ci.latest_version('1607.03015'), 'v1')
            self.assertEqual(get.call_args.args[0], 'https://arxiv.org/abs/1607.03015')
            self.assertIsNone(ci.latest_version('1607.03016'))

    def test_pool_decides_version(self):
        lease = {'2501.00001': dict(user='alice', status='claimed', version='v3')}
        with mock.patch.object(ci, 'load', lambda name, default=None: lease if name == 'claims.json' else default), \
                mock.patch.object(ci, 'latest_version', lambda pid: 'v4'):
            self.assertEqual(ci.paper_version('2501.00001', 'Alice', 'v1'), 'v3')   # 领取时记下的版本，不管提交里写什么
            self.assertEqual(ci.paper_version('2501.00001', 'bob', 'v1'), 'v4')     # 别人：现查最新版
        with mock.patch.object(ci, 'load', lambda name, default=None: {}), mock.patch.object(ci, 'latest_version', lambda pid: None):
            self.assertEqual(ci.paper_version('2501.00001', 'bob', 'v2'), 'v2')     # 查不到才用提交里写的


if __name__ == '__main__':
    unittest.main()


class QualityGate(unittest.TestCase):
    def lean(self, verdicts, frozen=0):
        claims = {}
        for i, v in enumerate(verdicts):
            claims[f'A{i}.claim_1'] = dict(user='w', paper=f'p{i}', status='frozen' if i < frozen else ('disputed' if v == 'problem' else 'pending'),
                                           reviews=[dict(user='desk-ai', verdict=v, at=f't{i:03d}')])
        return dict(claims=claims, forms={})

    def test_reviewing_other_papers_does_not_fill_own_unresolved_quota(self):
        s = self.lean(['problem'])
        s['claims']['A2s1.claim_1'] = dict(form='A2s1', status='second', user='w', paper='p2')
        s['forms']['A3s1'] = dict(second_of='A3.claim_1')
        s['claims']['A3s1.claim_1'] = dict(form='A3s1', status='retired', user='w', paper='p3')
        self.assertEqual(ci.unresolved_papers(s, 'W'), {'p0'})

    def test_low_quality_limits_new_papers(self):
        bad = self.lean(['problem'] * 8 + ['ok'] * 4, frozen=0)
        self.assertEqual(ci.quality(bad, 'W'), (12, 8))
        self.assertIn('超过一半', ci.quality_gate(bad, 'w', 'new'))
        good = self.lean(['problem'] * 3 + ['ok'] * 9)
        self.assertIsNone(ci.quality_gate(good, 'w', 'new'))           # 过半才限
        few = self.lean(['problem'] * 6)
        self.assertIsNone(ci.quality_gate(few, 'w', 'new'))            # 审过不到 10 条不限
        fixed = self.lean(['problem'] * 8 + ['ok'] * 4, frozen=12)
        fixed['claims'] = {k: dict(v, status='frozen') if i >= 4 else v for i, (k, v) in enumerate(fixed['claims'].items())}
        stuck = ci.unresolved_papers(fixed, 'w')
        self.assertEqual(len(stuck), 0)
        self.assertIsNone(ci.quality_gate(fixed, 'w', 'new'))          # 没过审的论文不到 5 篇：照常

    def test_coverage_ignores_non_core_results(self):
        f = dict(coverage=dict(
            results=['Theorem 1', 'Main Theorem 2', 'Lemma 3', 'Proposition 4', 'Corollary 5',
                     'Example 6', 'Remark 7', 'Fact 8', 'Claim 9', 'Eq. (10)', 'PR1', 'Reduction 2', 'Example after Theorem 1'],
            missing=['Corollary 5', 'Example 6', 'Remark 7', 'Fact 8', 'Claim 9', 'Eq. (10)', 'PR1', 'Reduction 2', 'Example after Theorem 1'],
        ))
        frac, miss = ci.coverage(f)
        self.assertEqual(miss, ['Corollary 5'])
        self.assertAlmostEqual(frac, 4 / 5)

    def test_owner_cover_merges_incremental_forms_deduplicated_by_label(self):
        import desk
        res = ['Theorem 1', 'Lemma 2', 'Theorem 3']
        forms = {
            'A1': dict(id='A1', paper='p', user='Alice', issue=1,
                       coverage=dict(results=res, missing=['Theorem 3'])),
            'A2': dict(id='A2', paper='p', user='alice', issue=2,
                       coverage=dict(results=res, missing=['Theorem 1'])),
        }
        claims = {
            'A1.claim_1': dict(id='A1.claim_1', form='A1', paper='p', user='Alice', label='Theorem 1', status='proved'),
            'A1.claim_2': dict(id='A1.claim_2', form='A1', paper='p', user='Alice', label='Lemma 2', status='disputed'),
            'A2.claim_1': dict(id='A2.claim_1', form='A2', paper='p', user='alice', label='Lemma 2', status='frozen'),
            'A2.claim_2': dict(id='A2.claim_2', form='A2', paper='p', user='alice', label='Theorem 3', status='proved'),
        }
        lean = dict(forms=forms, claims=claims)
        # 单独看 A1 只有 Theorem 1（Lemma 2 是 disputed 不算覆盖，Theorem 3 缺）；合并 A1+A2 后全部 3/3 覆盖
        _, frac, miss = ci.owner_cover(lean, 'p')
        self.assertAlmostEqual(frac, 1.0)
        self.assertEqual(miss, [])
        self.assertEqual(desk.user_cover(lean, 'p', 'Alice')[1:], (1.0, []))
        self.assertEqual(ci.open_missing(lean, 'p'), [])
        self.assertEqual(desk.open_missing(lean, 'p'), [])
        # 如果 A2 还没交 Theorem 3，只交了重复的 Theorem 1 + 修好的 Lemma 2：按 label 去重，比例仍是 2/3，缺 Theorem 3
        claims.pop('A2.claim_2')
        claims['A2.claim_3'] = dict(id='A2.claim_3', form='A2', paper='p', user='alice', label='Theorem 1', status='proved')
        forms['A2']['coverage']['missing'] = ['Theorem 3']
        _, frac2, miss2 = ci.owner_cover(lean, 'p')
        self.assertAlmostEqual(frac2, 2 / 3)
        self.assertEqual(miss2, ['Theorem 3'])
        self.assertEqual(desk.user_cover(lean, 'p', 'Alice')[2], ['Theorem 3'])
        self.assertEqual(ci.open_missing(lean, 'p'), ['Theorem 3'])
        self.assertEqual(desk.open_missing(lean, 'p'), ['Theorem 3'])

    def test_quality_excludes_collateral_intended_and_caps_per_paper(self):
        claims = {}
        # 同一篇大论文的 20 条 problem，最多只占窗口 QUALITY_PER_PAPER（5）条
        for i in range(20):
            claims[f'A1.claim_{i}'] = dict(user='w', paper='big', label=f'Lemma {i}', status='disputed',
                                           reviews=[dict(user='desk-ai', verdict='problem', note='写错了', at=f't{i:03d}')])
        # 历史连坐（本身没问题）和 (intended) 命题不计入质量闸门
        claims['A2.claim_1'] = dict(user='w', paper='p2', label='Theorem 1', status='disputed',
                                    reviews=[dict(user='desk-ai', verdict='problem', note='覆盖不全，整份退回（漏了 Lemma 2）', at='u1')])
        claims['A2.claim_2'] = dict(user='w', paper='p2', label='Theorem 1 (intended)', status='disputed',
                                    reviews=[dict(user='desk-ai', verdict='problem', note='没有按印刷版写', at='u2')])
        # 连坐但标注了「这条本身也有问题」的照算
        claims['A2.claim_3'] = dict(user='w', paper='p2', label='Lemma 2', status='disputed',
                                    reviews=[dict(user='desk-ai', verdict='problem', note='覆盖不全，整份退回（漏了 Lemma 3）；这条本身也有问题：少了条件', at='u3')])
        # 另外 6 篇正常过审的论文
        for i in range(6):
            claims[f'A{10 + i}.claim_1'] = dict(user='w', paper=f'ok{i}', label='Theorem 1', status='frozen',
                                                reviews=[dict(user='desk-ai', verdict='ok', note='', at=f'v{i}')])
        n, bad = ci.quality(dict(claims=claims, forms={}), 'w')
        self.assertEqual((n, bad), (12, 6))       # big 占 5 + p2 占 1 + ok 占 6；6/12 未超过一半
        self.assertIsNone(ci.quality_gate(dict(claims=claims, forms={}), 'w', 'new'))

    def test_unsolved_statement_cap_blocks_spam_not_normal_flow(self):
        forms = {f'A{i}': dict(id=f'A{i}', paper=f'p{i}', user='w', package=True) for i in range(10)}
        claims = {f'A{i}.claim_1': dict(id=f'A{i}.claim_1', form=f'A{i}', paper=f'p{i}', user='w', status='frozen', reviews=[])
                  for i in range(10)}
        lean = dict(forms=forms, claims=claims)
        msg = ci.quality_gate(lean, 'w', 'new')
        self.assertIsNotNone(msg)
        self.assertIn('solve ', msg)
        # 其中一篇交了证明后降到 9 篇（< 10），立刻放行
        lean['claims']['A0.claim_1']['status'] = 'proved'
        self.assertIsNone(ci.quality_gate(lean, 'w', 'new'))


class Directions(unittest.TestCase):
    """方向表（ci.DIRECTIONS）：「序列与密码函数」并进编码、逻辑并进算法、新增物理与工程（docs/DOI_PAPERS.md「方向」）。"""
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        p = mock.patch.object(ci, 'DATA', Path(self.tmp.name))
        p.start(); self.addCleanup(p.stop)

    def test_canon_topic(self):
        self.assertEqual(ci.canon_topic('seq'), 'code')
        self.assertEqual(ci.canon_topic('phys'), 'phys')
        self.assertEqual(ci.canon_topic('nonsense'), 'other')
        self.assertEqual(ci.canon_topic(None), 'other')

    def test_migrate_and_sync(self):
        ci.save('tasks.json', [dict(id='a', topic='seq'), dict(id='b', topic='code'), dict(id='c', topic='other', field='math.LO'),
                               dict(id='d', topic='other', field='math.PR')])
        ci.save('papers.json', [dict(id='e', topic='seq'), dict(id='f')])
        ci.save('directions.json', [dict(id='code', name='编码与量子信息', open=1, audited=25, issues=1, pending=5),
                                    dict(id='seq', name='序列与密码函数', open=1, audited=15, issues=3, pending=4)])
        self.assertEqual(ci.migrate_topics(), 3)
        self.assertEqual([t['topic'] for t in ci.load('tasks.json', [])], ['code', 'code', 'alg', 'other'])
        self.assertEqual(ci.load('papers.json', []), [dict(id='e', topic='code'), dict(id='f')])
        self.assertEqual(ci.migrate_topics(), 0)   # 改过一次之后什么也不做
        ci.sync_counts(ci.load('tasks.json', []))
        dirs = {d['id']: d for d in ci.load('directions.json', [])}
        self.assertEqual(list(dirs), [d['id'] for d in ci.DIRECTIONS])
        self.assertNotIn('seq', dirs)
        self.assertEqual((dirs['code']['name'], dirs['code']['open'], dirs['code']['audited'], dirs['code']['issues']),
                         ('编码、密码与信息论', 2, 40, 4))
        self.assertEqual((dirs['alg']['open'], dirs['phys']['open'], dirs['other']['open']), (1, 0, 1))

    def test_sync_counts_without_directions_file_writes_nothing(self):
        ci.sync_counts([dict(id='a', topic='nt')])
        self.assertEqual(ci.load('directions.json', None), None)


class DoiIds(unittest.TestCase):
    def test_parse_and_normalise(self):
        self.assertEqual(ci.paper_id('add https://doi.org/10.3390/Photonics13010070'), 'doi:10.3390/photonics13010070')
        self.assertEqual(ci.paper_id('add （见 10.1364/oe.388832）.'.replace('（', '(').replace('）', ')')), 'doi:10.1364/oe.388832')
        self.assertEqual(ci.paper_id('claim doi:10.48550/arXiv.2501.01234'), '2501.01234')
        self.assertEqual(ci.paper_id('claim 2501.01234v2'), '2501.01234')
        self.assertEqual(ci.paper_id('formalise 10.1364/oe.27.004176'), 'doi:10.1364/oe.27.004176')   # 不被当成 arXiv 编号
        self.assertEqual(ci.norm_id('doi:10.5277/OA160312'), 'doi:10.5277/oa160312')

    def test_urls_and_versions(self):
        self.assertEqual(ci.paper_url('doi:10.5277/oa160312', 'published'), 'https://doi.org/10.5277/oa160312')
        self.assertEqual(ci.paper_url('2501.01234', 'v2'), 'https://arxiv.org/abs/2501.01234v2')
        self.assertEqual(ci.latest_version('doi:10.5277/oa160312'), ci.PUBLISHED)
        self.assertFalse(ci.in_deepmind('doi:10.5277/oa160312'))

    def test_doi_meta_reads_openalex(self):
        work = dict(title='Solar  concentrator', publication_year=2016, primary_topic=dict(field=dict(display_name='Energy')),
                    abstract_inverted_index={'We': [0], 'derive': [1], 'it': [2]},
                    best_oa_location=dict(is_oa=True, pdf_url='https://x.org/a.pdf', landing_page_url='https://x.org/a'),
                    locations=[dict(is_oa=True, pdf_url='https://x.org/a.pdf'), dict(is_oa=True, landing_page_url='https://arxiv.org/abs/2501.01234v1')])
        with mock.patch.object(ci, '_get', return_value=(200, json.dumps(work))):
            m = ci.doi_meta('doi:10.5277/oa160312')
        self.assertEqual((m['title'], m['year'], m['field'], m['abstract'], m['arxiv'], m['pdfs']),
                         ('Solar concentrator', 2016, 'Energy', 'We derive it', '2501.01234', ['https://x.org/a.pdf']))
        plain = dict(work, doi='https://doi.org/10.5277/OA160312', locations=[], best_oa_location=None,
                     primary_location=dict(source=dict(type='journal')))
        answers = {'openalex': (200, json.dumps(plain)), 's2': (200, json.dumps(dict(externalIds=dict(ArXiv='2501.01234'))))}
        with mock.patch.object(ci, '_get', side_effect=lambda url: answers['s2' if 'semanticscholar' in url else 'openalex']):
            m = ci.doi_meta('doi:10.5277/oa160312/')
        self.assertEqual((m['arxiv'], m['doi'], m['source']), ('2501.01234', 'doi:10.5277/oa160312', 'journal'))   # S2 兜底、规范 DOI
        with mock.patch.object(ci, '_get', return_value=(404, '')):
            self.assertIsNone(ci.doi_meta('doi:10.5277/none'))
        with mock.patch.object(ci, '_get', return_value=(503, '')):
            self.assertRaises(RuntimeError, ci.doi_meta, 'doi:10.5277/oa160312')

    def test_open_pdf_needs_real_pdf(self):
        got = {'https://a/html': (200, b'<html>'), 'https://b/pdf': (200, b'%PDF-1.7 ...')}
        url, sha = ci.open_pdf(['https://a/html', 'https://b/pdf'], get=lambda u: got[u])
        self.assertEqual(url, 'https://b/pdf')
        self.assertEqual(len(sha), 64)
        self.assertIsNone(ci.open_pdf(['https://a/html'], get=lambda u: got[u]))
