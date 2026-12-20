# Minimal interventions and CD40 blockade in a Boolean model of B-cell terminal differentiation

Slopped this one out in Z3 SMT + Exact Boolean Model Checker with Astra 6.3. Below are the checked files, the short PDF writeup, and how to re-run the check yourself.

- Area: Sjogren's Disease
- Checker: Z3 SMT + Exact Boolean Model Checker
- Outcome: formal_z3_model_audit
- Independent replay: passed
- Writeup check: PDF (4 pages) checked against the code
- Figure check: computed figures checked against the definitions and inspected visually
- Source: Mendez & Mendoza (2016), PLoS Comput Biol, DOI 10.1371/journal.pcbi.1004696 (Biodivine id-022 / CellCollective #2394) (https://doi.org/10.1371/journal.pcbi.1004696)

## Files

- Paper PDF: [paper.pdf](paper.pdf)
- Checked code and receipts: [verifier/](verifier/)
- GitHub Release: [proof-SjogrensBCellDiffZ3](https://github.com/crab-wise/math/releases/tag/proof-SjogrensBCellDiffZ3)

## Summary

With antigen, CD40 ligand and IL-21 present and IL-2 and IL-4 absent, the Mendez-Mendoza model has a unique fixed point with Blimp1 and XBP1 active. CD40 blockade leaves both active because ERK still suppresses Pax5 and Bcl6. Among interventions on at most three targets, exactly three pairs and eighteen triples are inclusion-minimal ways to eliminate all pathogenic minimal trap spaces while retaining a healthy one. None of four prespecified perturbations reduces the pathogenic trap count, a measure that cannot establish clinical benefit in Sjogren's disease.
