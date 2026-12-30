"""旧 PDF 输入的隔离、完整性和失败路径，不联网。"""
import hashlib
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import Mock, patch

import desk_pdf_input as pdf


class PDFInputTests(unittest.TestCase):
    data = b'%PDF-fixture'
    digest = hashlib.sha256(data).hexdigest()
    row = dict(provider='agy', input_reader=dict(format=pdf.READER, sha256=digest))

    def test_only_requested_bytes_and_known_reader_enter_sandbox(self):
        with (tempfile.TemporaryDirectory() as d, patch.object(pdf, '_wheel') as wheel,
              patch.dict(os.environ, {'GITHUB_ACTIONS': 'true', 'TEST_PRIVATE': 'never'}),
              patch.object(pdf.subprocess, 'run', return_value=Mock(returncode=0, stdout=b'previous')) as run):
            wheel.return_value = b'test wheel'
            prefix = ['sudo', '-u', 'outsider']
            for data, sandbox, rows in [(self.data, prefix, []), (self.data, [], [self.row]),
                                        (b'different', prefix, [self.row]),
                                        (self.data, prefix, [dict(self.row, provider='pirten')]),
                                        (self.data, prefix, [dict(self.row, input_reader=None)])]:
                self.assertEqual(pdf.attach('canonical', data, d, sandbox, 200, rows), 'canonical')
            wheel.assert_not_called()
            run.assert_not_called()
            view = pdf.attach('canonical', self.data, d, prefix, 200, [self.row, self.row])
            self.assertEqual(view, 'canonical')
            self.assertEqual(view.alternate, 'previous')
            self.assertEqual(view.digest, self.digest)
            self.assertEqual((Path(d) / 'reader.whl').read_bytes(), wheel.return_value)
            run.assert_called_once()
            args, kwargs = run.call_args
            self.assertEqual(args[0][:3], prefix)
            self.assertIn('-I', args[0])
            self.assertIn('-S', args[0])
            self.assertNotIn('TEST_PRIVATE', kwargs['env'])
            self.assertEqual(kwargs['cwd'], d)

    def test_failed_reader_leaves_standard_text_intact(self):
        for result in (subprocess.TimeoutExpired('reader', 60), OSError(), Mock(returncode=2, stdout=b'partial'),
                       Mock(returncode=0, stdout=b''), Mock(returncode=0, stdout=b'\xff'),
                       Mock(returncode=0, stdout=b'too long')):
            with (tempfile.TemporaryDirectory() as d, patch.object(pdf, '_wheel', return_value=b'test'),
                  patch.object(pdf.subprocess, 'run', side_effect=[result])):
                view = pdf.attach('default', self.data, d, ['sandbox'], 4, [self.row])
                self.assertIs(type(view), str)
                self.assertEqual(view, 'default')

    def test_tampered_package_never_runs(self):
        pdf._wheel.cache_clear()
        self.addCleanup(pdf._wheel.cache_clear)
        with (tempfile.TemporaryDirectory() as d, patch.object(pdf.urllib.request, 'urlopen') as fetch,
              patch.object(pdf.subprocess, 'run') as run):
            fetch.return_value.__enter__.return_value.read.return_value = b'untrusted'
            view = pdf.attach('default', self.data, d, ['sandbox'], 50, [self.row])
            self.assertIs(type(view), str)
            fetch.assert_called_once()
            run.assert_not_called()
