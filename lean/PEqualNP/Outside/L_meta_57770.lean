import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57770.Helpers

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.not, [3]⟩, ⟨GateOp.or, [1, 6]⟩, ⟨GateOp.not, [2]⟩, ⟨GateOp.or, [0, 8]⟩, ⟨GateOp.or, [1, 4]⟩, ⟨GateOp.and, [7, 9]⟩, ⟨GateOp.or, [4, 11]⟩, ⟨GateOp.and, [6, 10]⟩, ⟨GateOp.or, [0, 13]⟩, ⟨GateOp.and, [8, 14]⟩, ⟨GateOp.not, [12]⟩, ⟨GateOp.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_57770.Helpers

theorem PEqualNP.Outside.L_meta_57770 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (815975867 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57770.Helpers.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_57770.Helpers.witness]
