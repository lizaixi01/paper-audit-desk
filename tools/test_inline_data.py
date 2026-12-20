import hashlib
import json
from unittest import mock
import re
import tempfile
import unittest
from pathlib import Path

import inline_data


class InlineDataTest(unittest.TestCase):
    def test_inject_escapes_and_is_idempotent(self):
        html = '<html><body><div id="root"></div></body></html>'
        body = inline_data._dump({'findings': [{'t': '</script><b>x'}]})
        self.assertNotIn('</script>', body)
        once = inline_data.inject(html, body, '2026-12-15T00:00:00Z')
        m = re.search(r'<script type="application/json" id="desk-data" data-at="([^"]+)">(.*?)</script>', once, re.S)
        self.assertEqual(m.group(1), '2026-12-15T00:00:00Z')
        self.assertEqual(json.loads(m.group(2)), {'findings': [{'t': '</script><b>x'}]})
        self.assertTrue(once.endswith('</body></html>'))
        # 数据没变：原样保留（连同时间）；变了：换掉旧的一份，不叠加
        self.assertEqual(inline_data.inject(once, body, '2026-12-15T00:20:00Z'), once)
        # 数据没变但时间到了 30 分钟：只更新时间（前端只用 1 小时内的内嵌数据）
        later = inline_data.inject(once, body, '2026-12-15T00:31:00Z')
        self.assertIn('data-at="2026-12-15T00:31:00Z"', later)
        self.assertEqual(later.count('id="desk-data"'), 1)
        twice = inline_data.inject(once, inline_data._dump({'findings': []}), '2026-12-16T00:00:00Z')
        self.assertEqual(twice.count('id="desk-data"'), 1)
        self.assertIn('data-at="2026-12-16T00:00:00Z"', twice)

    def test_route_data_names_are_real_routes_and_files(self):
        routes = json.loads(inline_data.ROUTE_DATA.read_text(encoding='utf-8'))['routes']
        known = {r['path'] for r in json.loads(inline_data.SEO.read_text(encoding='utf-8'))['routes']}
        self.assertLessEqual(set(routes), known)
        for names in routes.values():
            for n in names:
                self.assertTrue(re.fullmatch(r'[a-z_]+', n), n)

    def test_main_skips_missing_pages_and_missing_files(self):
        with tempfile.TemporaryDirectory() as d:
            site = Path(d)
            (site / 'data').mkdir()
            (site / 'data' / 'overview.json').write_text('{"a": 1}', encoding='utf-8')
            (site / 'index.html').write_text('<body></body>', encoding='utf-8')
            self.assertEqual(inline_data.main([str(site)]), 0)
            got = (site / 'index.html').read_text(encoding='utf-8')
            self.assertIn('{"overview":{"a":1}}', got)   # findings.json 不存在：不写，不报错

    def test_tasks_are_slimmed_and_marked_partial(self):
        with tempfile.TemporaryDirectory() as d:
            data = Path(d)
            (data / 'tasks.json').write_text(json.dumps([{'id': 'a', 'title': 't', 'why': 'long', 'lean_ready': {'x': 1}}]), encoding='utf-8')
            got = json.loads(inline_data.payload(['tasks', 'overview'], data, {}))
            self.assertEqual(got, {'$partial': ['tasks'], 'tasks': [{'id': 'a', 'title': 't'}]})

    def test_publish_keeps_html_index_and_download_together(self):
        with tempfile.TemporaryDirectory() as d:
            site = Path(d)
            data = site / 'data'
            data.mkdir()
            index = site / 'index.html'
            index.write_text('<meta name="desk-entry" content="test"><body></body>')
            (data / 'overview.json').write_text('{"title":"</script>"}')
            for name in ('lean_detail', 'progress'):
                (data / (name + '.json')).write_text('{}')
            routes = site / 'routes.json'
            routes.write_text('{"routes":{"":["overview"]}}')
            seo = site / 'seo.json'
            seo.write_text('{"routes":[{"path":""}]}')
            with mock.patch.object(inline_data, 'ROUTE_DATA', routes), mock.patch.object(inline_data, 'SEO', seo):
                self.assertEqual(inline_data.main([str(site), '--publish']), 0)
                body = (data / 'views/index.json').read_bytes()
                rev = hashlib.sha256(body).hexdigest()
                self.assertIn(body.decode(), index.read_text())
                self.assertIn(f'data-rev="{rev}"', index.read_text())
                self.assertEqual(json.loads((data / 'views.json').read_text())['index']['rev'], rev)
                self.assertNotIn(b'</script>', body)
                (data / 'overview.json').unlink()
                with mock.patch('sys.stderr'):
                    self.assertEqual(inline_data.main([str(site), '--publish']), 1)

    def test_join_only_needs_pool_counts_and_cannot_trim_another_page(self):
        with tempfile.TemporaryDirectory() as d:
            data = Path(d)
            task = dict(id='a', title='Title', topic='t', skip_reports=[{}], year=2025, why='long')
            (data / 'tasks.json').write_text(json.dumps([task]))
            cache = {}
            slim = json.loads(inline_data.payload(['tasks'], data, cache, 'join'))
            self.assertEqual(slim['tasks'], [dict(id='a', topic='t', skip_reports=[{}])])
            self.assertEqual(json.loads(inline_data.payload(['tasks'], data, cache, 'dashboard'))['tasks'][0]['title'], 'Title')

    def test_evidence_is_only_sent_where_read_and_the_source_is_unchanged(self):
        with tempfile.TemporaryDirectory() as d:
            data = Path(d)
            row = dict(paper='a', source='desk', title='T', paper_title='P', model='M', checks=['proof'], text='evidence')
            (data / 'findings.json').write_text(json.dumps([row]))
            cache = {}
            def page(route):
                return json.loads(inline_data.payload(['findings'], data, cache, route))
            self.assertEqual(page('dashboard'), {'$partial': ['findings'], 'findings': [
                dict(paper='a', title='T', paper_title='P', model='M')]})
            self.assertEqual(page('results')['findings'], [dict(paper='a', source='desk')])
            self.assertEqual(page('findings'), {'findings': [row]})

    def test_first_screen_keeps_score_inputs_and_open_task_status_without_mutating_source(self):
        score = dict(user='u', kind='audit', source='desk', points=12.5, count=2)
        progress = dict(paper='p', total=4, finished=2, complete=False)
        claim = dict(status='done', user='u', leads=[{'paper': 'p'}])
        cache = {'lean_credits': [{**score, **progress, 'agent': 'agent'}],
                 'claims': {'p': {**claim, 'at': 'old', 'issue': 1}}}
        def page(name, route):
            return json.loads(inline_data.payload([name], Path('.'), cache, route))
        self.assertEqual(page('lean_credits', 'community'), {'lean_credits': [score], '$partial': ['lean_credits']})
        self.assertEqual(page('lean_credits', 'user')['lean_credits'], [{**score, **progress}])
        for route in ('results', 'dashboard', 'join', 'findings'):
            self.assertEqual(page('claims', route), {'claims': {'p': claim}, '$partial': ['claims']})
        self.assertEqual(page('claims', 'user')['claims']['p']['issue'], 1)
        self.assertEqual(cache['lean_credits'][0]['agent'], 'agent')

    def test_finding_search_retains_all_papers_but_only_evidence_needs_publication_info(self):
        cache = {
            'tasks': [dict(id=k, title=k, year=2023, doi='doi', accepted=True) for k in ('a', 'b', 'c')],
            'findings': [{'paper': 'a'}], 'lean_queue': [{'paper': 'b'}],
        }
        rows = json.loads(inline_data.payload(list(cache), Path('.'), cache, 'findings'))['tasks']
        self.assertEqual(rows[:2], cache['tasks'][:2])
        self.assertEqual(rows[2], dict(id='c', title='c', year=2023))
        self.assertEqual(json.loads(inline_data.payload(['tasks'], Path('.'), cache, 'results'))['tasks'], cache['tasks'])

    def test_failures_never_block_the_sync(self):
        self.assertEqual(inline_data.inject('<p>没有 body</p>', '{}', '2026-12-15T00:00:00Z'), '<p>没有 body</p>')
        with tempfile.TemporaryDirectory() as d:
            site = Path(d)
            (site / 'data').mkdir()
            (site / 'results.html').write_text('<body></body>', encoding='utf-8')
            (site / 'data' / 'tasks.json').write_text('{oops', encoding='utf-8')   # 坏 JSON
            self.assertEqual(inline_data.main([str(site)]), 0)   # 只警告
            (site / 'data' / 'tasks.json').write_text('[]', encoding='utf-8')
            self.assertEqual(inline_data.main([str(site)]), 0)   # 没有 lean.json：lean_index 不写
            self.assertNotIn('lean_index', (site / 'results.html').read_text(encoding='utf-8'))


if __name__ == '__main__':
    unittest.main()
