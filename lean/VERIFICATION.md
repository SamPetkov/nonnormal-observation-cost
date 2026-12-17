# Verification on 17 December 2026

Lean 4.31.0 elaborated the 8 proof modules in `NonnormalObservationCost/`. Each compiled module passed a separate `leanchecker --verbose` replay. The import file [`NonnormalObservationCost.lean`](NonnormalObservationCost.lean) was then compiled against those same modules and passed its own replay. The check used prebuilt dependencies with Mathlib at `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`.

[`CheckAxioms.lean`](CheckAxioms.lean) printed the dependencies of 86 selected declarations. The only axioms reported were `propext`, `Classical.choice` and `Quot.sound`.

See the [statement guide](SCOPE.md) for the hypotheses and the arguments that remain outside Lean. The [replay instructions](REPLAY.md) give the Lake commands for a fresh checkout.

## SHA-256 of the release inputs

```text
9638ded6dd1295ee5a3abf4aeb1f500f28d53c8f8a1d021af13ada6cd1b60198  CheckAxioms.lean
6964f008d77e7679ca76e60678711de5b14bd204d66fd5fe6fee9b5d0bd90f99  NonnormalObservationCost.lean
66f0bed9f85a53277f8d61c40b93a5c539ead3377602df63f72536ca3e0ded80  NonnormalObservationCost/AffineBox.lean
d0ab055be3a33c7e1aa15f2cee8357036e62b7f12ebc9982d915a2c0b9fefa93  NonnormalObservationCost/AnalyticBounds.lean
e7d2bb582b50875885f2b58409a4273823e33e70f1fc2d9dd595d339930ba264  NonnormalObservationCost/Basic.lean
4ebeee0b22b92687cb80c71f340a46168f1037533eb79394069f83f124de87a6  NonnormalObservationCost/FourState.lean
08e741bcd4bd5609c6bfc1153f0536f044c9c0bfe3388e8820c7df9f17d08780  NonnormalObservationCost/InteractingPath.lean
8dedd6aade5b72e27193799207d42453ea1e9e5e842b236d52ab0f0d01df5054  NonnormalObservationCost/OrderedCompletion.lean
566bc0268eb6a569cab5fe4f0d76062756291afb258b2308330e83811135cfc8  NonnormalObservationCost/ScoresAndBounds.lean
eb4d5f96f12cfecf6741a49d67b668ce6fcf44d80900ef68ddab743f76c0122a  NonnormalObservationCost/TwoSidedClass.lean
f4211a2c60d2cc371d651cb92328097cc192ba8c7ababed3ab2ae5d6be8e248e  lakefile.toml
efac0b94923b2d8b6840cd35be9177ad0fc5ab2332f4f4311c98712cee92fdee  lean-toolchain
```
