import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143796 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (859779903 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9) := by
  exact ⟨⟨[⟨.or, [2, 3]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [5, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [10, 11]⟩, ⟨.and, [10, 11]⟩, ⟨.and, [10, 11]⟩], 9⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
