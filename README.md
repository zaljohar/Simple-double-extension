# Unrestricted Pairing in Two Extensions of DEST

This repository compiles both proofs in one Lean 4.36.0 project with pinned Mathlib dependencies.

| Theory | Endpoint in `Solution.lean` |
| --- | --- |
| DEST + U(V) + UP + UC₂ + unrestricted first-membership pairing | `DESTUVPairing.exists_model_with_pairing` |
| Original DEST + US + unrestricted first-membership pairing | `DESTUSPairing.exists_US_pairing_model` |

The US development also proves `DESTUSPairing.consistent_US_pairing` and `DESTUSPairing.mixed_cantorian_original`. These results concern two model constructions. The theorem names and source module paths of the universal-set proof use the `DESTUVPairing` namespace in this repository to avoid collisions with the US archive's existing `DESTPairing` declarations. The shared matching module is identical in both input archives.

[Read both proofs in the PDF](paper/DEST_Unrestricted_Pairing_Two_Proofs.pdf). It includes the mathematical arguments and the Lean source chains.

## Verify

Install Elan and run these commands from the repository root.

```sh
lake exe cache get
bash scripts/five-lock.sh
```

GitHub Actions runs the same suite on pushes and pull requests. The suite builds both proofs with `--trust=0`, checks both sets of formal semantic gates, compares eleven endpoints with the independent challenge fixture, and replays the same proof export with the five locks. Evidence is saved under `five-lock-evidence/`.

The workflow enables Comparator's sandbox by default. Manual dispatch supports a logged reduced-isolation option for trusted checkouts when Bubblewrap cannot create namespaces. The ordinary build and axiom audit can be run separately with `bash scripts/verify.sh`.
