import json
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
        self.assertEqual(inline_data.inject(once, body, '2026-12-16T00:00:00Z'), once)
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


if __name__ == '__main__':
    unittest.main()
