#!/usr/bin/env python3
"""Unit tests for `extract-inputs.py` normalization."""
import copy
import importlib.util
import json
import os
import unittest


def load_module():
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'extract-inputs.py')
    spec = importlib.util.spec_from_file_location('extract_inputs', path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


ei = load_module()


def sample_doc(line_shift=0, comment_text='keep me', doc_comment='certified flag'):
    return {
        'translated': {
            'fun_decls': [
                {
                    'item_meta': {
                        'span': {
                            'Value': [
                                1,
                                {
                                    'file_id': 0,
                                    'beg': {'line': 10 + line_shift, 'col': 0},
                                    'end': {'line': 20 + line_shift, 'col': 1},
                                },
                            ]
                        },
                        'attr_info': {
                            'attributes': [
                                {'DocComment': doc_comment},
                            ]
                        },
                    },
                    'body': {
                        'Structured': {
                            'comments': [
                                [12 + line_shift, [comment_text]],
                                [15 + line_shift, ['second line a', 'second line b']],
                            ],
                            'other_pairs': [
                                [12 + line_shift, ['not a comment']],
                            ],
                        }
                    },
                }
            ]
        }
    }


def norm_json(doc):
    files = {0: '{"Local":"src/example.rs"}'}
    return json.dumps(ei.normalize(copy.deepcopy(doc), files), sort_keys=True, separators=(',', ':'))


class NormalizeCommentsTest(unittest.TestCase):
    def test_line_shift_above_keeps_normalized_digest(self):
        a = norm_json(sample_doc(line_shift=0))
        b = norm_json(sample_doc(line_shift=52))
        # Isolate comments + span by making other_pairs identical
        doc_a = sample_doc(line_shift=0)
        doc_b = sample_doc(line_shift=52)
        doc_b['translated']['fun_decls'][0]['body']['Structured']['other_pairs'] = (
            doc_a['translated']['fun_decls'][0]['body']['Structured']['other_pairs']
        )
        self.assertEqual(norm_json(doc_a), norm_json(doc_b))
        # Non-comments key with the same [int, list[str]] shape is untouched
        self.assertNotEqual(a, b)

    def test_comment_text_change_changes_digest(self):
        a = norm_json(sample_doc(comment_text='keep me'))
        b = norm_json(sample_doc(comment_text='changed'))
        self.assertNotEqual(a, b)

    def test_comment_order_change_changes_digest(self):
        doc_a = sample_doc()
        doc_b = sample_doc()
        doc_b['translated']['fun_decls'][0]['body']['Structured']['comments'].reverse()
        self.assertNotEqual(norm_json(doc_a), norm_json(doc_b))

    def test_doc_comment_change_changes_digest(self):
        a = norm_json(sample_doc(doc_comment='certified flag'))
        b = norm_json(sample_doc(doc_comment='different doc'))
        self.assertNotEqual(a, b)

    def test_bool_and_malformed_entries_left_untouched(self):
        raw = {
            'comments': [
                [True, ['bool is not a line number']],
                [42, ['ok']],
                [43, [123]],
                ['not-int', ['keep']],
            ]
        }
        out = ei.normalize(raw, {})
        self.assertEqual(
            out['comments'],
            [
                [True, ['bool is not a line number']],
                ['ok'],
                [43, [123]],
                ['not-int', ['keep']],
            ],
        )


if __name__ == '__main__':
    unittest.main()
