import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143397 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18373275741811571952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨⟨[⟨.and, [1, 3]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [2, 11]⟩, ⟨.and, [8, 9]⟩], 13⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
