# Upstream Lean sources

This directory is an extract from [OpenAI's Lean repository at revision
231fff3d84657fd4e36282e32c099d048bbe6b68](https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/SetTheory/PartitionConsistency).
The upstream [Apache License 2.0](LICENSE) is included. The original module names and
namespaces are retained. The source used here is the first-order
`PartitionConsistency` development.

The logic and forcing modules other than `Forcing/HalvingTools.lean` are
copies of their upstream counterparts. `HalvingTools.lean` is a modified
extract assembled for this project from the general parts of
`Forcing/ProductNames.lean` and `Models/OrbitNames.lean`. It omits the
specialized single-diagram constructions and their imports, retaining
the general action, check-name, application, ordered-pair and collection
lemmas. It imports `Forcing/EquivariantMixing.lean` instead. The new work
on halving is in the separate [Halving](../Halving) namespace.

Upstream pinned Lean 4.34.1. This extract is checked locally with
Lean and Mathlib 4.36.0. No build of the rest of the OpenAI repository is required.
