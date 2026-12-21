import io
import json
import os
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).parent))
import ci
import desk
import doi_pdf

DOI = 'doi:10.5277/oa160312'
FIRST = 'https://publisher.example/a.pdf'
SECOND = 'https://archive.example/b.pdf'
PDF = b'%PDF-1.7\nbody\n%%EOF\n'


class Sources(unittest.TestCase):
    def test_oak_checks_article_metadata_not_references(self):
        url = 'https://oak.go.kr/repository/journal/1234/OPT_2013.pdf'
        page = ('<head><meta name="citation_doi" content="' + DOI[4:] + '">'
                '<meta name="citation_pdf_url" content="' + url.replace('https:', 'http:') + '"></head>')
        get = mock.Mock(return_value=(200, page))
        self.assertTrue(ci.oak_pdf(DOI, url, get))
        get.assert_called_once_with('https://oak.go.kr/central/journallist/journaldetail.do?article_seq=1234')
        get.reset_mock()
        for invalid in (url + '?x', url.replace('go.kr', 'go.kr.example'), url.replace('1234', '..')):
            self.assertFalse(ci.oak_pdf(DOI, invalid, get))
        get.assert_not_called()
        self.assertFalse(ci.oak_pdf(DOI, url.replace('2013', '2014'), get))
        get.return_value = 200, page.replace(DOI[4:], '10.1234/other') + DOI[4:]
        self.assertFalse(ci.oak_pdf(DOI, url, get))

    def test_oak_supplement_rechecked_after_outage(self):
        url = 'https://oak.go.kr/repository/journal/1234/OPT_2013.pdf'
        origin = 'https://koreascience.or.kr/article/JAKO1234.pdf'
        work = dict(doi=DOI[4:], title='Mirrors', locations=[
            dict(is_oa=True, version='publishedVersion', pdf_url=origin)])
        meta = ci.openalex_meta(DOI, get=lambda u: (404, '') if 'semanticscholar' in u else (200, json.dumps(work)))
        with mock.patch.object(ci, 'doi_meta', return_value=meta), \
                mock.patch.object(ci, '_get_bytes', return_value=(403, b'')), \
                mock.patch.object(ci, 'oak_pdf', return_value=True):
            self.submit(1, 'Check Eq. 2')
            self.assertIn('"original_issue": 1', self.submit(2, 'PDF: ' + url))
        with mock.patch.object(ci, 'openalex_meta', return_value=meta), \
                mock.patch.object(ci, '_get', return_value=(503, '')), \
                mock.patch.object(ci, '_get_bytes', return_value=(403, b'')) as fetch:
            ci.retry_dois()
            fetch.assert_called_once_with(origin, timeout=30)
        self.assertEqual(ci.load('proposals.json', [])[0]['preferred_pdf'], url)
        with mock.patch.object(ci, 'openalex_meta', return_value=meta), \
                mock.patch.object(ci, 'oak_pdf', return_value=True), \
                mock.patch.object(ci, '_get_bytes', return_value=(200, PDF)) as fetch:
            ci.retry_dois()
            fetch.assert_called_once_with(url, timeout=30)
        p, = ci.load('proposals.json', [])
        self.assertEqual((p['issue'], p['status'], p['pdf']), (1, 'pending', url))

    def archive_meta(self, **changes):
        oa = dict(doi=DOI[4:], title='Mirrors', locations=[dict(
            pdf_url=FIRST, is_oa=True, version='publishedVersion')])
        s2 = dict(paperId='abcd' + '1' * 36, externalIds=dict(DOI=DOI[4:].upper()), isOpenAccess=True,
                  openAccessPdf=dict(url=FIRST, status='GOLD', license='CCBY'))
        oa.update(changes.pop('work', {}))
        s2.update(changes)
        return ci.openalex_meta(DOI, get=lambda url: (200, json.dumps(s2 if 'semanticscholar' in url else oa)))

    def test_archive_requires_joint_published_match(self):
        mirror = 'https://pdfs.semanticscholar.org/abcd/' + '1' * 36 + '.pdf'
        self.assertEqual(self.archive_meta()['pdfs'], [FIRST, mirror])
        for change in [dict(isOpenAccess=False), dict(paperId='../' + 'a' * 37), dict(paperId=None),
                       dict(externalIds=dict(DOI='10.5277/other')), dict(work=dict(doi='10.5277/other')),
                       dict(work=dict(locations=[dict(pdf_url=FIRST, is_oa=True, version='acceptedVersion')])),
                       dict(openAccessPdf=dict(url=FIRST, status='GREEN', license='CCBY')),
                       dict(openAccessPdf=dict(url=FIRST, status='GOLD', license=None)),
                       dict(openAccessPdf=dict(url=SECOND, status='GOLD', license='CCBY'))]:
            with self.subTest(change=change):
                self.assertNotIn(mirror, self.archive_meta(**change)['pdfs'])

    def test_archive_rechecks_before_supplement_and_recovers_in_place(self):
        meta = self.archive_meta()
        mirror = meta['pdfs'][1]
        with mock.patch.object(ci, 'doi_meta', return_value=meta), \
                mock.patch.object(ci, '_get_bytes', side_effect=[(403, b''), (202, b'')]):
            self.submit(12, 'Check the integral')
        p, = ci.load('proposals.json', [])
        self.assertEqual((p['status'], p['pdf_failures']), ('waiting_pdf', [403, 202]))
        self.assertNotIn('pdf_sha256', p)
        self.assertIn('HTTP 403', desk.doi_receipt(p)['message'])
        self.assertEqual(desk.recommended_rows([p], [], 'owner')[0]['pdf_failures'], [403, 202])
        with mock.patch.object(ci, 'doi_meta', return_value=self.archive_meta(isOpenAccess=False)), \
                mock.patch.object(ci, '_get_bytes') as get:
            self.assertIn('unverified_pdf', self.submit(13, 'PDF: ' + mirror))
            get.assert_not_called()
        with mock.patch.object(ci, 'openalex_meta', return_value=meta), \
                mock.patch.object(ci, '_get_bytes', side_effect=[(403, b''), (200, PDF)]):
            ci.retry_dois()
        q, = ci.load('proposals.json', [])
        self.assertEqual((q['status'], q['pdf'], q['issue'], q['at']), ('pending', mirror, 12, p['at']))
        self.assertNotIn('pdf_failures', q)
        self.assertEqual(len(q['pdf_sha256']), 64)
        self.assertEqual(ci.load('tasks.json', []), [])

    def meta(self, doi=DOI, status='GOLD', public=True):
        oa = dict(title='Mirrors', locations=[dict(pdf_url=FIRST, is_oa=True)])
        s2 = dict(externalIds=dict(DOI=doi[4:]), isOpenAccess=public,
                  openAccessPdf=dict(url=SECOND, status=status))
        return ci.openalex_meta(DOI, get=lambda url: (200, json.dumps(s2 if 'semanticscholar' in url else oa)))

    def test_fallback(self):
        urls = self.meta()['pdfs']
        self.assertEqual(urls, [FIRST, SECOND])
        with mock.patch.object(ci, '_get_bytes', side_effect=[(403, b''), (200, PDF)]):
            self.assertEqual(ci.open_pdf(urls)[0], SECOND)
        for meta in (self.meta('doi:10.5277/other'), self.meta(status='GREEN'), self.meta(public=False)):
            self.assertEqual(meta['pdfs'], [FIRST])

    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        for key in ('DATA', 'ROOT'):
            patch = mock.patch.object(ci, key, Path(folder.name))
            patch.start()
            self.addCleanup(patch.stop)

    def submit(self, issue, body, user='owner'):
        with mock.patch.dict(os.environ, ISSUE_TITLE='add ' + DOI, ISSUE_BODY=body,
                             ISSUE_NUMBER=str(issue), ISSUE_USER=user):
            ci.add()
        return (ci.ROOT / 'comment.md').read_text('utf8')

    def test_supplement_original(self):
        with mock.patch.object(ci, 'doi_meta', return_value=self.meta()), \
                mock.patch.object(ci, '_get_bytes', return_value=(403, b'')) as fetch:
            self.submit(1, 'check eq. 2')
            p, = ci.load('proposals.json', [])
            fetch.reset_mock()
            self.assertIn('not_owner', self.submit(2, 'PDF: '+SECOND, 'other'))
            self.assertIn('unverified_pdf', self.submit(3, 'PDF: https://arbitrary.example/path'))
            fetch.assert_not_called()
            self.assertEqual(ci.load('proposals.json', []), [p])
            fetch.return_value = 200, PDF
            with mock.patch.object(ci, 'MAX_ADDS_PER_DAY', 1):
                self.assertIn('"original_issue": 1', self.submit(4, 'PDF: '+SECOND))
            fetch.assert_called_once_with(SECOND)
            q, = ci.load('proposals.json', [])
            self.assertEqual((q['pdf'], q['status']), (SECOND, 'pending'))
            for k in ('user', 'at', 'issue', 'note'):
                self.assertEqual(q[k], p[k])
            self.assertIn('duplicate', self.submit(5, 'PDF: '+SECOND))

    def test_revalidate_hint_on_retry(self):
        meta = self.meta()
        with mock.patch.object(ci, 'doi_meta', return_value=meta), \
                mock.patch.object(ci, '_get_bytes', return_value=(403, b'')):
            self.submit(1, 'PDF: '+SECOND+'\nMath')
        p, = ci.load('proposals.json', [])
        self.assertEqual((p['preferred_pdf'], p['note']), (SECOND, 'Math'))
        with mock.patch.object(ci, 'openalex_meta', return_value=dict(meta, pdfs=[FIRST])), \
                mock.patch.object(ci, '_get_bytes', return_value=(200, PDF)) as fetch:
            ci.retry_dois()
            fetch.assert_called_once_with(FIRST, timeout=30)
        self.assertNotIn('preferred_pdf', ci.load('proposals.json', [])[0])

    def test_supplement_converts_to_arxiv(self):
        meta = self.meta()
        with mock.patch.object(ci, 'doi_meta', return_value=meta), \
                mock.patch.object(ci, '_get_bytes', return_value=(403, b'')):
            self.submit(1, 'PDF: '+SECOND+'\nMath')
        before, = ci.load('proposals.json', [])
        arxiv = '2501.00007'
        with mock.patch.object(ci, 'doi_meta', return_value=dict(meta, arxiv=arxiv)), \
                mock.patch.object(ci, 'arxiv_meta', return_value=dict(title='Mirrors', field='physics.optics', year=2025)), \
                mock.patch.object(ci, 'in_deepmind', return_value=False), mock.patch.object(ci, '_get_bytes') as fetch:
            msg = self.submit(2, 'PDF: https://not-listed.example/a.pdf')
            fetch.assert_not_called()
        after, = ci.load('proposals.json', [])
        for key in ('issue', 'user', 'at', 'note', 'requested_doi'):
            self.assertEqual(before[key], after[key])
        for key in ('doi', 'version', 'preferred_pdf', 'pdf', 'pdf_sha256'):
            self.assertNotIn(key, after)
        self.assertEqual(after['id'], arxiv)
        self.assertIn('arXiv '+arxiv, msg)
        self.assertIn('未采用补交链接', msg)
        self.assertNotIn('已取得全文', msg)
        tag = json.loads(desk.RESULT.search(msg)[1])
        self.assertEqual((tag['original_issue'], tag['paper'], tag['pdf_result'], tag['pdf_used']),
                         (1, arxiv, 'arxiv', False))

    def test_arxiv_receipts_from_original_and_supplement(self):
        arxiv = '2501.00007'
        p = dict(id=arxiv, issue=1, user='owner', requested_doi=DOI, status='pending')
        for n, ack in [(1, dict(screen='waiting_pdf', paper=DOI)),
                       (2, dict(screen='pending', paper=arxiv, original_issue=1,
                                pdf_result='arxiv', pdf_used=False, message='等待初筛。'))]:
            for state in ('pending', 'ok', 'rejected'):
                with self.subTest(issue=n, state=state), mock.patch.object(desk, 'JSON', True), \
                        mock.patch.object(desk, 'soft_get', return_value=[p]), mock.patch.object(desk, 'tidy'), \
                        mock.patch.object(desk, 'poll_result', side_effect=[
                            dict(kind='add', issue=n, status='ok', **ack), dict(status=state)]) as poll, \
                        redirect_stdout(io.StringIO()) as buf:
                    self.assertEqual(desk.status(str(n)), desk.EXIT[state])
                    self.assertEqual(poll.call_args.args[0], 1)
                    result = json.loads(buf.getvalue())
                    self.assertEqual(result['status'], state)
                    self.assertEqual((result['paper'], result['pdf_result'], result['pdf_used']),
                                     (arxiv, 'arxiv', False))
                    self.assertIn(arxiv, result['message'])
                    self.assertIn('未采用', result['message'])
                    self.assertNotIn('补齐原文', result['message'])
                    if state != 'pending':
                        self.assertNotIn('等待初筛', result['message'])
        row, = desk.recommended_rows([p], [], 'owner')
        self.assertEqual((row['pdf_result'], row['pdf_used']), ('arxiv', False))

    def test_old_supplement_receipt_does_not_repeat_pdf_success(self):
        # 旧版机器人在正文里写了“已取得全文”，JSON 里没有 pdf_result。
        ack = dict(kind='add', issue=2, original_issue=1, status='ok', screen='pending',
                   paper='2501.00007', text='已在原推荐 #1 更新。已取得全文，等待初筛。')
        for state in ('pending', 'ok', 'rejected'):
            with self.subTest(state=state), mock.patch.object(desk, 'tidy'), \
                    mock.patch.object(desk, 'poll_result', side_effect=[dict(ack), dict(status=state)]) as poll, \
                    redirect_stdout(io.StringIO()) as buf:
                self.assertEqual(desk.status('2'), desk.EXIT[state])
                self.assertEqual(poll.call_args.args[0], 1)
                self.assertNotIn('已取得全文', buf.getvalue())
                result = json.loads(buf.getvalue())
                self.assertEqual((result['issue'], result['paper'], result['pdf_result'], result['pdf_used']),
                                 (1, '2501.00007', 'arxiv', False))
                self.assertIn('arXiv 2501.00007', result['message'])
                self.assertIn('未采用补交链接', result['message'])

    def test_retry_converts_old_doi_without_losing_original_issue(self):
        old = dict(id=DOI, doi=DOI[4:], version='published', status='waiting_pdf', issue=7,
                   user='owner', at='2026-12-15T00:00:00Z', note='Math', preferred_pdf=SECOND,
                   pdf=FIRST, pdf_sha256='stale')
        ci.save('proposals.json', [old])
        with mock.patch.object(ci, 'openalex_meta', return_value=dict(self.meta(), arxiv='2501.00007')), \
                mock.patch.object(ci, 'arxiv_meta', return_value=dict(title='Mirrors', field='physics.optics', year=2025)), \
                mock.patch.object(ci, 'in_deepmind', return_value=False), mock.patch.object(ci, '_get_bytes') as fetch:
            ci.retry_dois()
            fetch.assert_not_called()
        row, = ci.load('proposals.json', [])
        self.assertEqual((row['id'], row['status']), ('2501.00007', 'pending'))
        for key in ('issue', 'user', 'at', 'note'):
            self.assertEqual(row[key], old[key])
        for key in ('doi', 'version', 'preferred_pdf', 'pdf', 'pdf_sha256'):
            self.assertNotIn(key, row)
        self.assertEqual(row.get('requested_doi'), DOI)
        receipt = desk.doi_receipt(row)
        self.assertEqual((receipt['pdf_result'], receipt['pdf_used']), ('arxiv', False))
        self.assertNotIn('补齐原文', receipt['message'])

    def test_pending_alone_is_not_proof_of_download(self):
        p = dict(id=DOI, requested_doi=DOI, issue=7, status='pending')
        self.assertNotIn('补齐原文', desk.doi_receipt(p)['message'])
        p['pdf'] = FIRST
        self.assertNotIn('补齐原文', desk.doi_receipt(p)['message'])
        p['pdf_sha256'] = 'a' * 64
        self.assertIn('补齐原文', desk.doi_receipt(p)['message'])

    def test_first_recommendation_with_unused_pdf(self):
        with mock.patch.object(ci, 'doi_meta', return_value=dict(self.meta(), arxiv='2501.00007')), \
                mock.patch.object(ci, 'arxiv_meta', return_value=dict(title='Mirrors', field='physics.optics', year=2025)), \
                mock.patch.object(ci, 'in_deepmind', return_value=False), mock.patch.object(ci, '_get_bytes') as fetch:
            msg = self.submit(1, 'PDF: '+SECOND)
        fetch.assert_not_called()
        tag = json.loads(desk.RESULT.search(msg)[1])
        self.assertEqual((tag['paper'], tag['pdf_result'], tag['pdf_used']), ('2501.00007', 'arxiv', False))
        self.assertIn('未采用', msg)

    def test_transient_catalogue_failure(self):
        meta = self.meta()
        with mock.patch.object(ci, 'doi_meta', return_value=meta), \
                mock.patch.object(ci, '_get_bytes', return_value=(403, b'')):
            self.submit(1, 'PDF: '+SECOND)
        with mock.patch.object(ci, '_get', side_effect=[(200, json.dumps(dict(
                title='Mirrors', locations=[dict(pdf_url=FIRST, is_oa=True)]))), (503, '')]), \
                mock.patch.object(ci, '_get_bytes', return_value=(403, b'')) as fetch:
            ci.retry_dois()
            fetch.assert_called_once_with(FIRST, timeout=30)
        self.assertEqual(ci.load('proposals.json', [])[0]['preferred_pdf'], SECOND)
        with mock.patch.object(ci, 'openalex_meta', return_value=meta), \
                mock.patch.object(ci, '_get_bytes', return_value=(200, PDF)) as fetch:
            ci.retry_dois()
            fetch.assert_called_once_with(SECOND, timeout=30)

    def test_budget_limits_requests_and_defers_next_paper(self):
        meta = self.meta()
        with mock.patch.object(ci, 'doi_meta', return_value=meta), mock.patch.object(ci, 'open_pdf', return_value=None):
            self.submit(1, 'Math')
        p, = ci.load('proposals.json', [])
        ci.save('proposals.json', [p, dict(p, issue=2, id='doi:10.5277/test')])
        with mock.patch.object(ci.time, 'monotonic', side_effect=[0, 0, 3, 10]), \
                mock.patch.object(ci, 'openalex_meta', return_value=meta), \
                mock.patch.object(ci, '_get_bytes', return_value=(403, b'')) as fetch:
            ci.retry_dois(budget=10)
            fetch.assert_called_once_with(FIRST, timeout=7)
        self.assertNotIn('last_checked', ci.load('proposals.json', [])[1])

    def test_cli(self):
        with mock.patch.object(desk, 'JSON', True), mock.patch.object(desk, 'get', return_value=[]), \
                mock.patch.object(desk, 'gh', return_value='https://github.com/a/b/issues/2') as gh, \
                redirect_stdout(io.StringIO()) as buf:
            for u in ['http://example.org/pdf', 'https://user:password@host/pdf', SECOND+'#page=3']:
                with self.assertRaises(desk.Usage):
                    desk.add([DOI, '--pdf', u], False)
            desk.add([DOI, '--pdf', SECOND, 'Math'], False)
            gh.assert_called_once_with('--title', 'add '+DOI, body='PDF: '+SECOND+'\nMath')
            self.assertEqual(json.loads(buf.getvalue())['status'], 'pending')

    def test_status_follows_original(self):
        receipt = dict(kind='add', issue=9, original_issue=1, status='ok', screen='pending')
        done = dict(status='ok', claim='X')
        with mock.patch.object(desk, 'poll_result', side_effect=[receipt, done]) as poll, \
                mock.patch.object(desk, 'tidy'), mock.patch.object(desk, 'JSON', True), \
                redirect_stdout(io.StringIO()) as buf:
            self.assertEqual(desk.status('9', wait=True), 0)
            self.assertEqual(poll.call_args.args[0], 1)
            self.assertEqual(json.loads(buf.getvalue())['issue'], 1)


class Downloads(unittest.TestCase):
    def test_block_private_and_mixed(self):
        for local in ('127.0.0.1', '169.254.169.254', '::1', 'fd00::1', '::ffff:127.0.0.1'):
            records = [(None, None, None, None, (ip, 443)) for ip in ['8.8.8.8', local]]
            with mock.patch.object(doi_pdf.socket, 'getaddrinfo', return_value=records), \
                    mock.patch.object(doi_pdf.socket, 'create_connection') as sock:
                self.assertEqual(ci._get_bytes(FIRST), (0, b''))
                sock.assert_not_called()

    def fetch(self, data=PDF, length=None, redirect=None):
        res = mock.MagicMock(status=302 if redirect else 200, length=length)
        res.getheader.return_value = redirect
        res.read1.side_effect = io.BytesIO(data).read1
        with mock.patch.object(doi_pdf, 'public_ip', return_value='8.8.8.8'), \
                mock.patch.object(doi_pdf.socket, 'create_connection') as sock, \
                mock.patch.object(doi_pdf.ssl, 'create_default_context'), \
                mock.patch.object(doi_pdf.http.client, 'HTTPSConnection') as conn:
            conn.return_value.getresponse.return_value.__enter__.return_value = res
            out = ci._get_bytes(FIRST, limit=len(PDF))
            self.assertEqual(sock.call_count, 1)
            return out

    def test_checks(self):
        self.assertEqual(self.fetch(), (200, PDF))
        self.assertEqual(self.fetch(redirect='http://localhost/'), (0, b''))
        for b in [PDF[:-7], PDF+b'x', b'<html>']:
            self.assertFalse(self.fetch(data=b)[1])
        self.assertFalse(self.fetch(data=PDF[:-1], length=len(PDF))[1])
