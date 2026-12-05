import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25102
open PEqualNP.UniformTemplate

theorem tb_maskOf (N : Nat) (p : Nat → Bool) (t : Nat) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    split
    · rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h1 : t < N
      · have : t < N + 1 := by omega
        have : ¬ N = t := by omega
        simp_all
      · by_cases h2 : N = t
        · subst h2; simp_all
        · have h3 : ¬ t < N + 1 := by omega
          have h4 : ¬ t < N := by omega
          simp [h3, h4, h2]
    · rw [ih]
      by_cases h1 : t < N
      · have : t < N + 1 := by omega
        simp_all
      · by_cases h2 : N = t
        · subst h2; simp_all
        · have h3 : ¬ t < N + 1 := by omega
          have h4 : ¬ t < N := by omega
          simp [h3, h4]

theorem maskOf_ext {N : Nat} {p q : Nat → Bool} (h : ∀ t, t < N → p t = q t) :
    maskOf N p = maskOf N q := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [tb_maskOf, tb_maskOf]
  by_cases ht : t < N
  · simp [ht, h t ht]
  · simp [ht]

theorem and_maskOf (N : Nat) (p q : Nat → Bool) :
    maskOf N p &&& maskOf N q = maskOf N (fun t => p t && q t) := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_and, tb_maskOf, tb_maskOf, tb_maskOf]
  cases decide (t < N) <;> cases p t <;> cases q t <;> rfl

theorem or_maskOf (N : Nat) (p q : Nat → Bool) :
    maskOf N p ||| maskOf N q = maskOf N (fun t => p t || q t) := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_or, tb_maskOf, tb_maskOf, tb_maskOf]
  cases decide (t < N) <;> cases p t <;> cases q t <;> rfl

theorem not_maskOf (N : Nat) (p : Nat → Bool) :
    (2 ^ N - 1) ^^^ maskOf N p = maskOf N (fun t => !p t) := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_xor, tb_maskOf, tb_maskOf, Nat.testBit_two_pow_sub_one]
  cases decide (t < N) <;> cases p t <;> rfl

theorem maskOf_false (N : Nat) : maskOf N (fun _ => false) = 0 := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [tb_maskOf]; simp

theorem maskOf_full (N : Nat) (p : Nat → Bool) :
    maskOf N p = 2 ^ N - 1 ↔ ∀ t, t < N → p t = true := by
  constructor
  · intro h t ht
    have := congrArg (fun x => Nat.testBit x t) h
    simp only [tb_maskOf, Nat.testBit_two_pow_sub_one, ht, decide_true, Bool.true_and] at this
    exact this
  · intro h
    apply Nat.eq_of_testBit_eq; intro t
    rw [tb_maskOf, Nat.testBit_two_pow_sub_one]
    by_cases ht : t < N
    · simp [ht, h t ht]
    · simp [ht]

def enc (n x y z : Nat) : Nat := x + n * (y + n * z)

theorem dig_enc1 {n x y z : Nat} (hx : x < n) : dig n (enc n x y z) 1 = x := by
  simp [dig, enc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

theorem div_enc {n x y z : Nat} (hx : x < n) : enc n x y z / n = y + n * z := by
  unfold enc
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hx, Nat.zero_add]

theorem dig_enc2 {n x y z : Nat} (hx : x < n) (hy : y < n) : dig n (enc n x y z) 2 = y := by
  have : dig n (enc n x y z) 2 = (enc n x y z / n) % n := by simp [dig]
  rw [this, div_enc hx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]

theorem dig_enc3 {n x y z : Nat} (hx : x < n) (hy : y < n) (hz : z < n) :
    dig n (enc n x y z) 3 = z := by
  have : dig n (enc n x y z) 3 = (enc n x y z / n / n) % n := by
    simp [dig, Nat.div_div_eq_div_mul, pow_two]
  rw [this, div_enc hx, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hy,
    Nat.zero_add, Nat.mod_eq_of_lt hz]

theorem setDig_enc2 {n x y z : Nat} (v : Nat) (hx : x < n) (hy : y < n) :
    setDig n (enc n x y z) 2 v = enc n x v z := by
  unfold setDig
  rw [dig_enc2 hx hy]
  simp only [enc, show 2 - 1 = 1 from rfl, pow_one]
  have h1 : x + n * (y + n * z) = (x + n * n * z) + y * n := by ring
  have h2 : x + n * (v + n * z) = (x + n * n * z) + v * n := by ring
  rw [h1, h2, Nat.add_sub_cancel]

theorem setDig_enc3 {n x y z : Nat} (v : Nat) (hx : x < n) (hy : y < n) (hz : z < n) :
    setDig n (enc n x y z) 3 v = enc n x y v := by
  unfold setDig
  rw [dig_enc3 hx hy hz]
  simp only [enc, show 3 - 1 = 2 from rfl]
  have h1 : x + n * (y + n * z) = (x + n * y) + z * n ^ 2 := by ring
  have h2 : x + n * (y + n * v) = (x + n * y) + v * n ^ 2 := by ring
  rw [h1, h2, Nat.add_sub_cancel]

theorem enc_lt {n x y z : Nat} (hx : x < n) (hy : y < n) (hz : z < n) : enc n x y z < n ^ 3 := by
  unfold enc
  have h1 : y + n * z ≤ n - 1 + n * (n - 1) := by
    have := Nat.mul_le_mul_left n (show z ≤ n - 1 by omega); omega
  have h2 : x + n * (y + n * z) ≤ n - 1 + n * (n - 1 + n * (n - 1)) := by
    have := Nat.mul_le_mul_left n h1; omega
  have h3 : n - 1 + n * (n - 1 + n * (n - 1)) + 1 = n ^ 3 := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  omega

theorem enc_of_lt {n t : Nat} (ht : t < n ^ 3) :
    ∃ x y z, x < n ∧ y < n ∧ z < n ∧ t = enc n x y z := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at ht
    · exact h
  refine ⟨t % n, t / n % n, t / n / n, Nat.mod_lt _ hn, Nat.mod_lt _ hn, ?_, ?_⟩
  · rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity)]
    calc t < n ^ 3 := ht
      _ = _ := by ring
  · unfold enc
    have e1 := Nat.mod_add_div t n
    have e2 := Nat.mod_add_div (t / n) n
    rw [e2]; exact e1.symm

theorem exA (n : Nat) (P : Nat → Nat → Bool) :
    maskOf (n ^ 3) (fun t => (List.range n).any fun v =>
      (maskOf (n ^ 3) (fun s => P (dig n s 1) (dig n s 2) && (dig n s 2 == dig n s 3))).testBit
        (setDig n t 2 v))
    = maskOf (n ^ 3) (fun t => P (dig n t 1) (dig n t 3)) := by
  apply maskOf_ext; intro t ht
  obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := enc_of_lt ht
  rw [dig_enc1 hx, dig_enc3 hx hy hz]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨v, hv, h⟩
    rw [setDig_enc2 v hx hy, tb_maskOf, dig_enc1 hx, dig_enc2 hx hv, dig_enc3 hx hv hz] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨-, h1, rfl⟩ := h
    exact h1
  · intro h
    refine ⟨z, hz, ?_⟩
    rw [setDig_enc2 z hx hy, tb_maskOf, dig_enc1 hx, dig_enc2 hx hz, dig_enc3 hx hz hz]
    simp [enc_lt hx hz hz, h]

theorem exB' (n : Nat) (P Q : Nat → Nat → Bool) :
    maskOf (n ^ 3) (fun t => (List.range n).any fun v =>
      (maskOf (n ^ 3) (fun s => P (dig n s 1) (dig n s 3) && Q (dig n s 3) (dig n s 2))).testBit
        (setDig n t 3 v))
    = maskOf (n ^ 3) (fun t => (List.range n).any fun w => P (dig n t 1) w && Q w (dig n t 2)) := by
  apply maskOf_ext; intro t ht
  obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := enc_of_lt ht
  rw [dig_enc1 hx, dig_enc2 hx hy]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨v, hv, h⟩
    rw [setDig_enc3 v hx hy hz, tb_maskOf, dig_enc1 hx, dig_enc2 hx hy, dig_enc3 hx hy hv] at h
    simp only [Bool.and_eq_true] at h
    exact ⟨v, hv, by simp [h.2.1, h.2.2]⟩
  · rintro ⟨v, hv, h⟩
    refine ⟨v, hv, ?_⟩
    rw [setDig_enc3 v hx hy hz, tb_maskOf, dig_enc1 hx, dig_enc2 hx hy, dig_enc3 hx hy hv]
    simp only [Bool.and_eq_true] at h
    simp [enc_lt hx hy hv, h.1, h.2]

def rules : List Rule :=
  [Rule.prev 13, Rule.eq 2 3, Rule.and 1 2, Rule.ex 2 3, Rule.eq 1 2, Rule.eq 3 2, Rule.not 6,
   Rule.E 3 2, Rule.not 8, Rule.and 7 9, Rule.and 4 10, Rule.ex 3 11, Rule.or 5 12]

def newR (n m : Nat) (R : Nat → Nat → Bool) (x y : Nat) : Bool :=
  (x == y) || (List.range n).any fun w => R x w && (!(w == y) && !adj m w y)

theorem eA (n : Nat) (R : Nat → Nat → Bool) :
    maskOf (n ^ 3) (fun t => (List.range n).any fun v =>
      (maskOf (n ^ 3) (fun s => R (dig n s 1) (dig n s 2) && (dig n s 2 == dig n s 3))).testBit
        (setDig n t 2 v))
    = maskOf (n ^ 3) (fun t => R (dig n t 1) (dig n t 3)) := exA n R

theorem eB (n m : Nat) (R : Nat → Nat → Bool) :
    maskOf (n ^ 3) (fun t => (List.range n).any fun v =>
      (maskOf (n ^ 3) (fun s => R (dig n s 1) (dig n s 3) &&
        (!(dig n s 3 == dig n s 2) && !adj m (dig n s 3) (dig n s 2)))).testBit (setDig n t 3 v))
    = maskOf (n ^ 3) (fun t => (List.range n).any fun w =>
        R (dig n t 1) w && (!(w == dig n t 2) && !adj m w (dig n t 2))) :=
  exB' n R (fun w y => !(w == y) && !adj m w y)

theorem round13 (n m : Nat) (prv : List Nat) (R : Nat → Nat → Bool)
    (h : getRel prv 13 = maskOf (n ^ 3) (fun t => R (dig n t 1) (dig n t 2))) :
    getRel (PEqualNP.UniformTemplate.round n 3 m rules prv) 13 =
      maskOf (n ^ 3) (fun t => newR n m R (dig n t 1) (dig n t 2)) := by
  unfold PEqualNP.UniformTemplate.round rules
  simp only [getRel] at h
  simp only [List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append]
  simp only [evalRule, getRel, h, List.getD_cons_succ, List.getD_cons_zero, Nat.add_one_sub_one]
  simp only [and_maskOf, or_maskOf, not_maskOf, eA, eB, newR]

def Rk (n m : Nat) : Nat → Nat → Nat → Bool
  | 0 => fun _ _ => false
  | k + 1 => newR n m (Rk n m k)

theorem Rk_succ (n m k : Nat) : Rk n m (k + 1) = newR n m (Rk n m k) := rfl

theorem iter_succ' (n r m : Nat) (rl : List Rule) : ∀ k (s : List Nat),
    iter n r m rl (k + 1) s = PEqualNP.UniformTemplate.round n r m rl (iter n r m rl k s) := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih => intro s; rw [iter, ih (PEqualNP.UniformTemplate.round n r m rl s)]; rfl

theorem inv (n m : Nat) : ∀ k, getRel (iter n 3 m rules k (rules.map fun _ => 0)) 13 =
    maskOf (n ^ 3) (fun t => Rk n m k (dig n t 1) (dig n t 2)) := by
  intro k
  induction k with
  | zero =>
    show getRel (rules.map fun _ => (0 : Nat)) 13 = maskOf (n ^ 3) (fun _ => false)
    rw [maskOf_false]; rfl
  | succ k ih =>
    rw [iter_succ', round13 n m _ (Rk n m k) ih]; rfl

theorem Rk_mono (n m : Nat) : ∀ k x y, Rk n m k x y = true → Rk n m (k + 1) x y = true := by
  intro k
  induction k with
  | zero => intro x y h; simp [Rk] at h
  | succ k ih =>
    intro x y h
    rw [Rk_succ] at h ⊢
    simp only [newR, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range,
      Bool.and_eq_true] at h ⊢
    rcases h with h | ⟨w, hw, h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨w, hw, ih x w h1, h2⟩

theorem Rk_congr (n m i x : Nat) (h : ∀ w, w < n → Rk n m i x w = Rk n m (i + 1) x w) :
    ∀ y, Rk n m (i + 1) x y = Rk n m (i + 2) x y := by
  intro y
  show newR n m (Rk n m i) x y = newR n m (Rk n m (i + 1)) x y
  unfold newR
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range, Bool.and_eq_true]
  constructor
  · rintro (h1 | ⟨w, hw, h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨w, hw, by rw [← h w hw]; exact h1, h2⟩
  · rintro (h1 | ⟨w, hw, h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨w, hw, by rw [h w hw]; exact h1, h2⟩

def cnt (n m x j : Nat) : Nat := ((Finset.range n).filter fun w => Rk n m j x w = true).card

theorem stable_exists (n m x : Nat) :
    ∃ i, i ≤ n ∧ ∀ w, w < n → Rk n m i x w = Rk n m (i + 1) x w := by
  by_contra hne
  push_neg at hne
  have grow : ∀ j, j ≤ n + 1 → j ≤ cnt n m x j := by
    intro j
    induction j with
    | zero => intro _; omega
    | succ j ih =>
      intro hj
      obtain ⟨w, hw, hd⟩ := hne j (by omega)
      have hlt : cnt n m x j < cnt n m x (j + 1) := by
        apply Finset.card_lt_card
        refine ⟨fun v hv => ?_, fun hsub => ?_⟩
        · simp only [Finset.mem_filter] at hv ⊢
          exact ⟨hv.1, Rk_mono n m j x v hv.2⟩
        · have hw1 : Rk n m (j + 1) x w = true := by
            cases h1 : Rk n m j x w
            · cases h2 : Rk n m (j + 1) x w
              · exact absurd (h1.trans h2.symm) hd
              · rfl
            · exact Rk_mono n m j x w h1
          have := hsub (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hw, hw1⟩)
          simp only [Finset.mem_filter] at this
          exact hd (this.2.trans hw1.symm)
      have := ih (by omega)
      omega
  have h1 := grow (n + 1) le_rfl
  have h2 : cnt n m x (n + 1) ≤ n := by
    unfold cnt
    calc _ ≤ (Finset.range n).card := Finset.card_filter_le _ _
      _ = n := Finset.card_range n
  omega

theorem stable_after (n m x : Nat) : ∀ k, n ≤ k → ∀ y, y < n → Rk n m (k + 1) x y = Rk n m k x y := by
  obtain ⟨i, hi, hst⟩ := stable_exists n m x
  have forever : ∀ k, i ≤ k → ∀ w, w < n → Rk n m k x w = Rk n m (k + 1) x w := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact hst
    | succ k _ ih => intro w _; exact Rk_congr n m k x ih w
  intro k hk y hy
  exact (forever k (by omega) y hy).symm

theorem sound (n m : Nat) : ∀ k x y, y < n → Rk n m k x y = true →
    ∀ S : Nat → Bool, S x = true →
      (∀ u v : Nat, u < n → v < n → S u = true → u ≠ v → adj m u v = false → S v = true) →
      S y = true := by
  intro k
  induction k with
  | zero => intro x y _ h; simp [Rk] at h
  | succ k ih =>
    intro x y hy h S hS hcl
    rw [Rk_succ] at h
    simp only [newR, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range,
      Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with h | ⟨w, hw, h1, h2, h3⟩
    · rw [← h]; exact hS
    · have hSw := ih x w hw h1 S hS hcl
      exact hcl w y hw hy hSw (by intro e; subst e; simp at h2) h3

theorem complete (n m k x y : Nat) (hn : 1 ≤ n) (hk : n ≤ k) (hy : y < n)
    (hc : ∀ S : Nat → Bool, S x = true →
      (∀ u v : Nat, u < n → v < n → S u = true → u ≠ v → adj m u v = false → S v = true) →
      S y = true) : Rk n m k x y = true := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  apply hc (fun v => Rk n m (k' + 1) x v)
  · rw [Rk_succ]; simp [newR]
  · intro u v hu hv hSu huv hadj
    have h2 : Rk n m (k' + 2) x v = true := by
      rw [Rk_succ]
      simp only [newR, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range,
        Bool.and_eq_true, Bool.not_eq_true']
      right
      refine ⟨u, hu, hSu, ?_, hadj⟩
      simp [huv]
    rw [stable_after n m x (k' + 1) hk v hv] at h2
    exact h2
theorem setDig_enc1 {n x y z : Nat} (v : Nat) (hx : x < n) :
    setDig n (enc n x y z) 1 v = enc n v y z := by
  unfold setDig; rw [dig_enc1 hx]; unfold enc; simp; omega

theorem ex2 (n : Nat) (Q : Nat → Nat → Nat → Bool) :
    maskOf (n ^ 3) (fun t => (List.range n).any fun v =>
      (maskOf (n ^ 3) (fun s => Q (dig n s 1) (dig n s 2) (dig n s 3))).testBit (setDig n t 2 v))
    = maskOf (n ^ 3) (fun t => (List.range n).any fun v => Q (dig n t 1) v (dig n t 3)) := by
  apply maskOf_ext; intro t ht
  obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := enc_of_lt ht
  rw [dig_enc1 hx, dig_enc3 hx hy hz]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨v, hv, h⟩
    rw [setDig_enc2 v hx hy, tb_maskOf, dig_enc1 hx, dig_enc2 hx hv, dig_enc3 hx hv hz] at h
    simp only [Bool.and_eq_true] at h
    exact ⟨v, hv, h.2⟩
  · rintro ⟨v, hv, h⟩
    refine ⟨v, hv, ?_⟩
    rw [setDig_enc2 v hx hy, tb_maskOf, dig_enc1 hx, dig_enc2 hx hv, dig_enc3 hx hv hz]
    simp [enc_lt hx hv hz, h]

theorem ex1 (n : Nat) (Q : Nat → Nat → Nat → Bool) :
    maskOf (n ^ 3) (fun t => (List.range n).any fun v =>
      (maskOf (n ^ 3) (fun s => Q (dig n s 1) (dig n s 2) (dig n s 3))).testBit (setDig n t 1 v))
    = maskOf (n ^ 3) (fun t => (List.range n).any fun v => Q v (dig n t 2) (dig n t 3)) := by
  apply maskOf_ext; intro t ht
  obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := enc_of_lt ht
  rw [dig_enc2 hx hy, dig_enc3 hx hy hz]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨v, hv, h⟩
    rw [setDig_enc1 v hx, tb_maskOf, dig_enc1 hv, dig_enc2 hv hy, dig_enc3 hv hy hz] at h
    simp only [Bool.and_eq_true] at h
    exact ⟨v, hv, h.2⟩
  · rintro ⟨v, hv, h⟩
    refine ⟨v, hv, ?_⟩
    rw [setDig_enc1 v hx, tb_maskOf, dig_enc1 hv, dig_enc2 hv hy, dig_enc3 hv hy hz]
    simp [enc_lt hv hy hz, h]

def T : List Rule := rules ++ [Rule.not 13, Rule.ex 2 14, Rule.ex 1 15]

theorem foldl_len (n r m : Nat) (prv : List Nat) : ∀ (L : List Rule) (cur : List Nat),
    (L.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) cur).length = cur.length + L.length := by
  intro L
  induction L with
  | nil => intro cur; simp
  | cons rl L ih => intro cur; rw [List.foldl_cons, ih]; simp; omega

theorem rules_round_len (n m : Nat) (prv : List Nat) :
    (PEqualNP.UniformTemplate.round n 3 m rules prv).length = 13 := by
  unfold PEqualNP.UniformTemplate.round; rw [foldl_len]; rfl

theorem roundT (n m : Nat) (prv : List Nat) (R : Nat → Nat → Bool)
    (h : getRel prv 13 = maskOf (n ^ 3) (fun t => R (dig n t 1) (dig n t 2))) :
    getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 13 =
        maskOf (n ^ 3) (fun t => newR n m R (dig n t 1) (dig n t 2)) ∧
    getRel (PEqualNP.UniformTemplate.round n 3 m T prv) 16 =
        maskOf (n ^ 3) (fun _ => (List.range n).any fun a => (List.range n).any fun b => !newR n m R a b) := by
  have hA := round13 n m prv R h
  have hlen := rules_round_len n m prv
  set cur := PEqualNP.UniformTemplate.round n 3 m rules prv with hcur
  set e14 := evalRule n 3 m prv cur (Rule.not 13) with h14
  set e15 := evalRule n 3 m prv (cur ++ [e14]) (Rule.ex 2 14) with h15
  set e16 := evalRule n 3 m prv (cur ++ [e14] ++ [e15]) (Rule.ex 1 15) with h16
  have e : PEqualNP.UniformTemplate.round n 3 m T prv = cur ++ [e14] ++ [e15] ++ [e16] := by
    unfold T; unfold PEqualNP.UniformTemplate.round
    rw [List.foldl_append]; rfl
  have g14 : getRel (cur ++ [e14]) 14 = maskOf (n ^ 3) (fun t => !newR n m R (dig n t 1) (dig n t 2)) := by
    unfold getRel
    rw [List.getD_append_right _ _ _ _ (by omega), hlen]
    show e14 = _
    rw [h14]; show (2 ^ (n ^ 3) - 1) ^^^ getRel cur 13 = _
    rw [hA, not_maskOf]
  have g15 : getRel (cur ++ [e14] ++ [e15]) 15 =
      maskOf (n ^ 3) (fun t => (List.range n).any fun v => !newR n m R (dig n t 1) v) := by
    unfold getRel
    rw [List.getD_append_right _ _ _ _ (by simp [hlen]), List.length_append, hlen]
    show e15 = _
    rw [h15]; show maskOf (n ^ 3) (fun t => (List.range n).any fun v =>
      Nat.testBit (getRel (cur ++ [e14]) 14) (setDig n t 2 v)) = _
    rw [g14]
    exact ex2 n (fun a b _ => !newR n m R a b)
  refine ⟨?_, ?_⟩
  · rw [e]; unfold getRel
    rw [List.append_assoc, List.append_assoc, List.getD_append _ _ _ _ (by omega)]
    exact hA
  · rw [e]; unfold getRel
    rw [List.getD_append_right _ _ _ _ (by simp [hlen]), List.length_append, List.length_append, hlen]
    show e16 = _
    rw [h16]; show maskOf (n ^ 3) (fun t => (List.range n).any fun v =>
      Nat.testBit (getRel (cur ++ [e14] ++ [e15]) 15) (setDig n t 1 v)) = _
    rw [g15]
    exact ex1 n (fun a _ _ => (List.range n).any fun v => !newR n m R a v)

theorem invT (n m : Nat) : ∀ k, getRel (iter n 3 m T k (T.map fun _ => 0)) 13 =
    maskOf (n ^ 3) (fun t => Rk n m k (dig n t 1) (dig n t 2)) := by
  intro k
  induction k with
  | zero =>
    show getRel (T.map fun _ => (0 : Nat)) 13 = maskOf (n ^ 3) (fun _ => false)
    rw [maskOf_false]; rfl
  | succ k ih =>
    rw [iter_succ', (roundT n m _ (Rk n m k) ih).1]; rfl

theorem lastT (n m k : Nat) : getRel (iter n 3 m T (k + 1) (T.map fun _ => 0)) 16 =
    maskOf (n ^ 3) (fun _ => (List.range n).any fun a => (List.range n).any fun b => !Rk n m (k + 1) a b) := by
  rw [iter_succ', (roundT n m _ (Rk n m k) (invT n m k)).2]; rfl

theorem Rk_self (n m k x : Nat) : Rk n m (k + 1) x x = true := by
  rw [Rk_succ]; simp [newR]

theorem split_iff (n m K : Nat) (hn : 1 ≤ n) (hK : n ≤ K) :
    ((List.range n).any fun a => (List.range n).any fun b => !Rk n m K a b) = true ↔
    (∃ s : ℕ → Bool, (∃ u : ℕ, u < n ∧ s u = true) ∧ (∃ v : ℕ, v < n ∧ s v = false) ∧
      ∀ u v : ℕ, u < n → v < n → s u = true → s v = false → adj m u v = true) := by
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  simp only [List.any_eq_true, List.mem_range, Bool.not_eq_true']
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    refine ⟨fun v => Rk n m (K' + 1) a v, ⟨a, ha, Rk_self n m K' a⟩, ⟨b, hb, hab⟩, ?_⟩
    intro u v hu hv hsu hsv
    by_contra hadj
    have hadj' : adj m u v = false := by simpa using hadj
    by_cases huv : u = v
    · subst huv; rw [hsu] at hsv; exact absurd hsv (by simp)
    · have h2 : Rk n m (K' + 1 + 1) a v = true := by
        rw [Rk_succ]
        simp only [newR, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range,
          Bool.and_eq_true, Bool.not_eq_true']
        right
        refine ⟨u, hu, hsu, ?_, hadj'⟩
        simp [huv]
      rw [stable_after n m a (K' + 1) hK v hv] at h2
      simp only at hsv
      rw [hsv] at h2; exact absurd h2 (by simp)
  · rintro ⟨s, ⟨u0, hu0, hs0⟩, ⟨v0, hv0, hs1⟩, hjoin⟩
    refine ⟨u0, hu0, v0, hv0, ?_⟩
    cases e : Rk n m (K' + 1) u0 v0
    · rfl
    · exfalso
      have := sound n m (K' + 1) u0 v0 hv0 e s hs0 (by
        intro u v hu hv hsu huv hadj
        by_contra hsv
        have hsv' : s v = false := by simpa using hsv
        have := hjoin u v hu hv hsu hsv'
        rw [this] at hadj; exact absurd hadj (by simp))
      rw [hs1] at this; exact absurd this (by simp)

end PEqualNP.Outside.L_lib_25102

theorem PEqualNP.Outside.L_lib_25102 : (
  ∀ n m : ℕ, 1 ≤ n →
    let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.prev 13, PEqualNP.UniformTemplate.Rule.eq 2 3, PEqualNP.UniformTemplate.Rule.and 1 2, PEqualNP.UniformTemplate.Rule.ex 2 3, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.eq 3 2, PEqualNP.UniformTemplate.Rule.not 6, PEqualNP.UniformTemplate.Rule.E 3 2, PEqualNP.UniformTemplate.Rule.not 8, PEqualNP.UniformTemplate.Rule.and 7 9, PEqualNP.UniformTemplate.Rule.and 4 10, PEqualNP.UniformTemplate.Rule.ex 3 11, PEqualNP.UniformTemplate.Rule.or 5 12, PEqualNP.UniformTemplate.Rule.not 13, PEqualNP.UniformTemplate.Rule.ex 2 14, PEqualNP.UniformTemplate.Rule.ex 1 15]
    PEqualNP.UniformTemplate.WellFormed 3 false T = true ∧
    (PEqualNP.UniformTemplate.answer n 3 m T = true ↔
      (∃ s : ℕ → Bool, (∃ u : ℕ, u < n ∧ s u = true) ∧ (∃ v : ℕ, v < n ∧ s v = false) ∧
        ∀ u v : ℕ, u < n → v < n → s u = true → s v = false → PEqualNP.UniformTemplate.adj m u v = true))
  ) := by
  intro n m hn T
  refine ⟨by decide, ?_⟩
  have hK : n ≤ 16 * n ^ 3 := by
    have : n ≤ n ^ 3 := by
      calc n = n ^ 1 := (pow_one n).symm
        _ ≤ n ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  show PEqualNP.UniformTemplate.answer n 3 m PEqualNP.Outside.L_lib_25102.T = true ↔ _
  unfold PEqualNP.UniformTemplate.answer
  dsimp only
  obtain ⟨K', hK'⟩ : ∃ K', 16 * n ^ 3 = K' + 1 := ⟨16 * n ^ 3 - 1, by
    have : 1 ≤ n ^ 3 := Nat.one_le_pow _ _ (by omega); omega⟩
  have hl : PEqualNP.Outside.L_lib_25102.T.length = 16 := rfl
  rw [hl, hK', PEqualNP.Outside.L_lib_25102.lastT n m K']
  rw [beq_iff_eq, PEqualNP.Outside.L_lib_25102.maskOf_full]
  rw [← PEqualNP.Outside.L_lib_25102.split_iff n m (K' + 1) hn (by omega)]
  have h0 : 0 < n ^ 3 := pow_pos (by omega) 3
  constructor
  · intro h; exact h 0 h0
  · intro h t _; exact h

