import json
import tempfile
import unittest
from pathlib import Path
from unittest import mock

import ci
import desk
import lean_store
import web_data


def sample():
    forms = {
        'A1': dict(id='A1', paper='p', user='u', issue=1, skipped=[dict(label='Lemma 7', why='旧版说明')]),
        'A2': dict(id='A2', paper='p', user='u', issue=2),
        'A3': dict(id='A3', paper='p', user='u', issue=3),
        'S1': dict(id='S1', paper='p', user='desk-ai', issue=4, second_of='A1.c'),
    }

    def claim(fid, label, **kwargs):
        return dict(id=f'{fid}.c', form=fid, paper='p', user=forms[fid]['user'],
                    label=label, original='原文', plain='白话', status='frozen', **kwargs)

    claims = {
        'A2.c': claim('A2', 'Theorem 2', attached=1),
        'A1.c': claim('A1', 'Theorem 1', reviews=[dict(user='reviewer', note='完整意见', readback='完整复述')],
                      attached=dict(module='Sub.A1', name='refute_claim_c'),
                      judge=dict(severity='轻微', recompute=dict(ok=True, script='print(1)', output='1\n'),
                                 version=dict(ok=True), reasons=[dict(reason='依据')]),
                      differ=dict(outcome='unclear', verdicts=[dict(provider='openai', matches=True, why='原票')]),
                      ai_equiv=dict(tries=2, errors=['原报错']),
                      publication_reviews=[dict(kind='severity', at='now', note='旧理由')]),
        'A3.c': claim('A3', 'Theorem 1'),
        'S1.c': claim('S1', 'Theorem 1'),
    }
    return dict(forms=forms, claims=claims, models={'p': 'model'})


class LeanStorageTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.path = Path(self.tmp.name) / 'lean.json'
        self.state = sample()

    def test_legacy_migration_is_lossless_and_preserves_order(self):
        original = json.dumps(self.state, ensure_ascii=False, indent=1) + '\n'
        self.path.write_text(original, encoding='utf-8')
        before = web_data.render(self.path)
        with mock.patch.object(ci, 'DATA', self.path.parent):
            self.assertEqual(ci.load('lean.json', {}), self.state)
            ci.save('lean.json', self.state)
            restored = ci.load('lean.json', {})
        self.assertEqual(json.dumps(restored, ensure_ascii=False, indent=1) + '\n', original)
        self.assertEqual(before, web_data.render(self.path))
        root = json.loads(self.path.read_bytes())
        archive = json.loads((self.path.parent / 'lean_archive.json').read_bytes())
        self.assertEqual(list(root['forms']), ['A2', 'A3', 'S1'])
        self.assertEqual(list(archive['forms']), ['A1'])
        self.assertEqual(list(archive['claims']), ['A1.c'])
        self.assertEqual(archive['claims']['A1.c']['attached'], True)
        self.assertEqual(archive['claims']['A1.c']['judge']['recompute'], {'ok': True})
        self.assertNotIn('readback', archive['claims']['A1.c']['reviews'][0])
        # No-op save leaves identical files (and mtimes).
        files = [self.path] + [self.path.parent / name for name in desk.lean_parts(root)]
        mtimes = [f.stat().st_mtime_ns for f in files]
        lean_store.save(self.path, restored)
        self.assertEqual(mtimes, [f.stat().st_mtime_ns for f in files])

    def test_history_and_standalone_desk_remain_readable_after_changes(self):
        lean_store.save(self.path, self.state)
        with mock.patch.object(desk, 'fetch', side_effect=lambda path: (self.path.parent / path.removeprefix('data/')).read_text(encoding='utf-8')):
            self.assertEqual(desk.get('lean.json'), self.state)
        # A newer claim loses approval: the still-frozen old claim becomes active again.
        self.state['claims']['A3.c']['status'] = 'pending'
        self.state['claims']['A1.c']['judge']['recompute']['output'] = 'changed'
        lean_store.save(self.path, self.state)
        self.assertIn('A1.c', json.loads(self.path.read_bytes())['claims'])
        self.assertEqual(lean_store.load(self.path), self.state)
        # The standalone local fallback uses the same decoder.
        with mock.patch.object(desk, 'ROOT', self.path.parent), mock.patch.object(desk, 'fetch', side_effect=OSError):
            data = self.path.parent / 'data'
            data.mkdir()
            lean_store.save(data / 'lean.json', self.state)
            self.assertEqual(desk.get('lean.json'), self.state)

    def test_missing_or_wrong_part_fails_without_returning_partial_state(self):
        lean_store.save(self.path, self.state)
        manifest = desk.lean_parts(json.loads(self.path.read_bytes()))
        name = next(name for name in manifest if name.startswith('lean_blobs/'))
        part = self.path.parent / name
        part.write_text('{}', encoding='utf-8')
        with self.assertRaisesRegex(ValueError, 'storage part mismatch'):
            lean_store.load(self.path)
        part.unlink()
        with self.assertRaises(FileNotFoundError):
            lean_store.load(self.path)

    def test_failed_publish_rolls_back_every_changed_part(self):
        lean_store.save(self.path, self.state)
        root = json.loads(self.path.read_bytes())
        paths = [self.path] + [self.path.parent / name for name in desk.lean_parts(root)]
        before = {path: path.read_bytes() for path in paths}
        self.state['claims']['A1.c']['original'] = '修改'
        self.state['claims']['A1.c']['judge']['severity'] = '实质性'
        replace = lean_store.os.replace

        def fail_root(src, dst):
            if dst == self.path:
                raise OSError('publish failed')
            return replace(src, dst)

        with mock.patch.object(lean_store.os, 'replace', side_effect=fail_root):
            with self.assertRaisesRegex(OSError, 'publish failed'):
                lean_store.save(self.path, self.state)
        self.assertEqual({path: path.read_bytes() for path in paths}, before)

    def test_unused_shards_are_removed(self):
        lean_store.save(self.path, self.state)
        root = json.loads(self.path.read_bytes())
        old = set(desk.lean_parts(root))
        empty = dict(forms={}, claims={})
        lean_store.save(self.path, empty)
        new = set(desk.lean_parts(json.loads(self.path.read_bytes())))
        self.assertEqual(new, {'lean_archive.json'})
        self.assertTrue(all(not (self.path.parent / name).exists() for name in old - new))
        self.assertEqual(lean_store.load(self.path), empty)
