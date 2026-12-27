import base64
import io
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch
import zlib

import desk_draft as draft
import desk_equiv


def envelope(data):
    return draft.PACKED + base64.b64encode(data).decode('ascii')


class DraftBatchTests(unittest.TestCase):
    row = dict(claim='A1.claim_1', kind='second', text='-- 中文 ∀ ℕ\n')

    def test_roundtrip_both_variables_and_legacy_format(self):
        for var, entry in ((draft.VARIABLE, self.row),
                           (desk_equiv.VARIABLE, dict(kind='equiv', claim='A2.claim_1', source='theorem solution'))):
            batch = [dict(entry, claim=f'A1.claim_{i}') for i in range(1, 11)]
            for value in (json.dumps(batch), draft.pack(batch)):
                with patch.dict(os.environ, {var: value}):
                    self.assertEqual(list(draft.rows(var).values()), batch)

    def test_bad_input_never_yields_partial_drafts(self):
        raw = json.dumps([self.row]).encode()
        z = zlib.compress(raw)
        for value in (draft.PACKED + '!', envelope(b'bad'), envelope(z[:-1]), envelope(z + b'!'),
                      envelope(z + z), envelope(zlib.compress(b'\xff')), envelope(zlib.compress(b'{}')),
                      envelope(zlib.compress(raw + b' ' * draft.MAX_BATCH_BYTES)),
                      draft.PACKED + 'a' * draft.MAX_VARIABLE_BYTES):
            with patch.dict(os.environ, {draft.VARIABLE: value}):
                self.assertEqual(draft.rows(), {})

    def test_no_silent_dedup_or_mixed_lanes(self):
        other = dict(self.row, claim='A1.claim_2')
        for rows in ([], {}, [1], [dict(self.row, claim='bad')], [self.row, self.row],
                     [self.row, dict(other, kind='equiv')], [dict(self.row, text='x' * draft.MAX_BATCH_BYTES)]):
            with self.assertRaises(ValueError):
                draft.pack(rows)
        with patch.object(draft, 'MAX_VARIABLE_BYTES', 10), self.assertRaises(ValueError):
            draft.pack([self.row])
        raw = json.dumps([self.row, other, self.row]).encode()
        with patch.dict(os.environ, {draft.VARIABLE: envelope(zlib.compress(raw))}):
            self.assertEqual(draft.rows(), {other['claim']: other})

    def test_cli_writes_once_and_does_not_print_the_batch(self):
        def pack_file(p, entries):
            data = json.dumps(entries).encode()
            with patch.object(sys, 'stdin', io.TextIOWrapper(io.BytesIO(data))), \
                    patch.object(sys, 'stdout', io.StringIO()) as out:
                code = draft.main(['pack', '--out', str(p)])
                self.assertNotIn('A1.claim_1', out.getvalue())
                return code, json.loads(out.getvalue())['status']

        with tempfile.TemporaryDirectory() as path:
            p = Path(path) / 'batch'
            self.assertEqual(pack_file(p, []), (2, 'blocked'))
            self.assertFalse(p.exists())
            self.assertEqual(pack_file(p, [self.row]), (0, 'packed'))
            self.assertEqual(pack_file(p, [dict(self.row, text='changed')]), (2, 'blocked'))
            self.assertEqual(draft.unpack(p.read_text()), [self.row])
