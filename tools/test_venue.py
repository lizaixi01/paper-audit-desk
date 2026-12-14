import json, unittest
from datetime import date

import venue

ARXIV = '''<feed xmlns="http://www.w3.org/2005/Atom" xmlns:arxiv="http://arxiv.org/schemas/atom">
<entry><id>http://arxiv.org/abs/1312.6260v1</id>
 <arxiv:journal_ref>Information and Computation 255(1) (2017):126-146</arxiv:journal_ref></entry>
<entry><id>http://arxiv.org/abs/2210.12249v1</id></entry>
<entry><id>http://arxiv.org/abs/2001.00001v2</id><arxiv:journal_ref>Submitted to JAMS</arxiv:journal_ref></entry>
<entry><id>http://arxiv.org/abs/math/0601001v3</id><arxiv:doi>10.1000/xyz</arxiv:doi></entry>
</feed>'''

OPENALEX = json.dumps({'results': [
    {'locations': [{'source': {'display_name': 'Journal of the AMS', 'type': 'journal'}, 'landing_page_url': 'https://doi.org/10.1090/x'},
                   {'source': {'display_name': 'arXiv (Cornell University)', 'type': 'repository'}, 'landing_page_url': 'http://arxiv.org/abs/1101.5851'}]},
    {'locations': [{'source': {'display_name': 'Research Square', 'type': 'repository'}, 'landing_page_url': 'https://doi.org/10.21203/rs'},
                   {'source': {'display_name': 'arXiv', 'type': 'repository'}, 'landing_page_url': 'https://arxiv.org/abs/2210.12249v1'}]},
]})


class VenueTest(unittest.TestCase):
    def test_parse_arxiv(self):
        got = venue.parse_arxiv(ARXIV)
        self.assertEqual(got['1312.6260'], 'Information and Computation 255(1) (2017):126-146')
        self.assertIsNone(got['2210.12249'])
        self.assertIsNone(got['2001.00001'])  # 「已投稿」不算发表
        self.assertEqual(got['math/0601001'], 'DOI 10.1000/xyz')

    def test_parse_openalex_maps_back_to_arxiv_id(self):
        got = venue.parse_openalex(OPENALEX)
        self.assertEqual(got, {'1101.5851': 'Journal of the AMS', '2210.12249': None})

    def test_parse_s2_ignores_arxiv_venue(self):
        self.assertIsNone(venue.parse_s2({'venue': 'arXiv.org', 'journal': {'name': 'ArXiv', 'volume': 'abs/2210.12249'}}))
        self.assertIsNone(venue.parse_s2({'venue': '', 'journal': None, 'publicationVenue': None}))
        self.assertEqual(venue.parse_s2({'venue': 'International Conference on Machine Learning', 'journal': {'name': 'ArXiv'}}),
                         'International Conference on Machine Learning')

    def test_decide_needs_every_source_for_preprint(self):
        oa, s2, ax = {'a': None, 'b': None, 'c': None}, {'a': None, 'b': 'ICML'}, {'a': None, 'b': None, 'c': None}
        self.assertEqual(venue.decide('a', oa, s2, ax), (None, True))
        self.assertEqual(venue.decide('b', oa, s2, ax), ('ICML', False))
        self.assertIsNone(venue.decide('c', oa, s2, ax))  # S2 没返回：不下结论，下次再查

    def test_due_rechecks_old_preprints_only(self):
        today = date(2026, 12, 14)
        self.assertTrue(venue.due({}, today, False))
        self.assertTrue(venue.due({'preprint': True, 'venue_checked': '2026-11-01'}, today, False))
        self.assertFalse(venue.due({'preprint': True, 'venue_checked': '2026-12-01'}, today, False))
        self.assertFalse(venue.due({'preprint': False, 'venue_checked': '2025-01-01'}, today, False))
        self.assertTrue(venue.due({'preprint': False, 'venue_checked': '2026-12-01'}, today, True))

    def test_apply_sets_and_clears_venue(self):
        rows = [{'id': 'a', 'venue': 'old'}, {'id': 'b'}, {'id': 'c'}]
        n = venue.apply(rows, {'a': (None, True), 'b': ('JAMS', False)}, date(2026, 12, 14))
        self.assertEqual(n, 2)
        self.assertEqual(rows[0], {'id': 'a', 'preprint': True, 'venue_checked': '2026-12-14'})
        self.assertEqual(rows[1], {'id': 'b', 'preprint': False, 'venue_checked': '2026-12-14', 'venue': 'JAMS'})
        self.assertEqual(rows[2], {'id': 'c'})


if __name__ == '__main__':
    unittest.main()
