import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58357.Helpers

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [1, 3]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.not, [5]⟩, ⟨GateOp.or, [0, 8]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [0, 10]⟩, ⟨GateOp.and, [4, 7]⟩, ⟨GateOp.or, [6, 12]⟩, ⟨GateOp.or, [7, 9]⟩, ⟨GateOp.or, [1, 14]⟩, ⟨GateOp.or, [11, 13]⟩, ⟨GateOp.not, [16]⟩, ⟨GateOp.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_58357.Helpers

theorem PEqualNP.Outside.L_meta_58357 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (279104953 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58357.Helpers.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_58357.Helpers.witness]
