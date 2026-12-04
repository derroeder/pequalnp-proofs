import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_145581 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1084258154756116239 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.not, [5]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [1, 7]⟩, ⟨.not, [2]⟩, ⟨.and, [8, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
