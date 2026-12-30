# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Exact zero-float verifier for online strategy-proof facility reallocation. | Sections 2, 6 | 1 s |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |

## How to run

Start Python programs with `python3` from the directory containing the program.
The timed programs ran in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte.
The timed runs used Python 3.11.2.
The Python import scan found no third-party imports.

## Files that the paper promises

Files named in the paper or its accompanying notes:

- `evidence/prior-work/searchlog.md`: a copy; the use of our search accounts and the names of our working sessions are taken out; the record files that it names are not here; two printouts of our own check program are left out, whose one hit is candidate C2. SHA-256 of the original: `f1500e769a9034a59358af446de566d50e5f3abcdeb4d5ca8c69b31db61c7afb`; of this copy: `c3b941df4a613cd4740785cdb6f4611a372adbf29fbcb7fffb9cdc579d6f9353`.

These files belong to the edition 2026-12-30-v6 of the paper.

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `aee5b85b10824197c0870c27ee1272d24c1e6ec5e7de08898fbc0057a33e7936`; of this copy: `5239cd8908acecfc5b910f0826e9c1750a16a505b79c8167e8105789f61b2ff0`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. Also, the description explains local file access. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.
