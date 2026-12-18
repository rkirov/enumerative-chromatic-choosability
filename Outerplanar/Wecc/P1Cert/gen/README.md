# Generators for the P1c certificate modules

These scripts produced `Outerplanar/Wecc/P1Cert/K{5,6,7,8}*.lean` (Proposition P1c of
`ai_research_notes/k24free/FABLE_CHAINS.md` for k = 5..8). Lean checks every certificate, so the
scripts are needed only to regenerate the modules, not to trust them.

- `cert4.py` — certificate search (dual probability vectors per role) and Python check.
- `lgen.py` — Python mirror of the Lean enumeration order (`genF` in `ChainP1Enum.lean`).
- `tree.py` — split tree over type multiplicities (leaves ≤ 60 structures), mirrors `ChainP1Cov`.
- `roles.py`, `cert2.py`, `cert3.py`, `gen_lean.py` — helpers imported by the above.
- `gen_lean2.py` — Lean emitter (≤ 50 records per chunk module, one `decide +kernel` per record).

Written by Claude (2026-12-18).
