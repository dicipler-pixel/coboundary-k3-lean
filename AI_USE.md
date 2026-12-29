# AI use

The research questions and the physics behind this library are Jeromie
Beasley's. AI tools (Claude and ChatGPT) were used to search the literature,
write and repair Lean proofs, and organise this repository. The structure of
the replication module (`CoboundaryK3/Replication.lean`) was drafted by Grok
(xAI) and completed with Claude. The staircase module (`CoboundaryK3/Staircase.lean`) was drafted
with Grok's assistance. The conversion to Lean's module system and the Palomar packaging were done
by Claude.

No statement here rests on an AI's say-so. Every proof is checked by the Lean
kernel and replayed by `leanchecker` on every push, the three theorems of `Challenge.lean`
are also replayed in two independently written kernels, every
theorem's axioms are audited, and every false control must be rejected for the
check to pass. What the statements mean, and what they do not claim, is set
out in plain words in `README.md` and `LIMITATIONS.md`.
