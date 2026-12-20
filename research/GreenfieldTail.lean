import Mathlib.Data.Fin.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

namespace OddTail

def first (n i : ℕ) : ℕ := if i % 2 = 0 then i / 2 else i / 2 + n

def second (n i : ℕ) : ℕ :=
  if i % 2 = 0 then i / 2 + n else if i + 1 = 2*n then 0 else i / 2 + 1

def reflect (n u j : ℕ) : ℕ :=
  if j+u+2 ≤ n then n-2-j-u else 2*n-2-j-u

def third (n u i : ℕ) : ℕ :=
  if i < n then reflect n u i + n else reflect n u (i-n)

variable {n u i j : ℕ}

theorem first_lt (hi : i < 2*n) : first n i < 2*n := by
  unfold first
  split <;> omega

theorem second_lt (hi : i < 2*n) : second n i < 2*n := by
  unfold second
  split_ifs <;> omega

theorem reflect_lt (hu : u < n) (hi : i < n) : reflect n u i < n := by
  unfold reflect
  split <;> omega

theorem third_lt (hu : u < n) (hi : i < 2*n) : third n u i < 2*n := by
  unfold third
  split
  · have := reflect_lt hu (show i < n by omega)
    omega
  · have := reflect_lt hu (show i - n < n by omega)
    omega

theorem first_inj (hi : i < 2*n) (hj : j < 2*n) (he : first n i = first n j) :
    i = j := by
  unfold first at he
  split_ifs at he <;> omega

theorem second_inj (hi : i < 2*n) (hj : j < 2*n) (he : second n i = second n j) :
    i = j := by
  unfold second at he
  split_ifs at he <;> omega

theorem reflect_inj (hu : u < n) (hi : i < n) (hj : j < n)
    (he : reflect n u i = reflect n u j) : i = j := by
  unfold reflect at he
  split_ifs at he <;> omega

theorem third_inj (hu : u < n) (hi : i < 2*n) (hj : j < 2*n)
    (he : third n u i = third n u j) : i = j := by
  unfold third at he
  split_ifs at he with h g
  · exact reflect_inj hu h g (by omega)
  · have := reflect_lt hu (show j-n < n by omega)
    omega
  · have := reflect_lt hu (show i-n < n by omega)
    omega
  · have := reflect_inj hu (show i-n < n by omega) (show j-n < n by omega) he
    omega

theorem pair_sum (hi : i < 2*n) :
    first n i + second n i = if i+1 = 2*n then 2*n-1 else n+i := by
  unfold first second
  split_ifs <;> omega

theorem row_sum (hu : u < n) (hi : i < 2*n) :
    first n i + second n i + third n u i = 3*n-2-u ∨
    first n i + second n i + third n u i = 4*n-2-u := by
  rw [pair_sum hi]
  unfold third reflect
  split_ifs <;> omega

def cell (hu : u < n) (z : Fin (2*n) × Fin 3) : Fin (3*(2*n)) :=
  ⟨if z.2.val = 0 then first n z.1.val else
    if z.2.val = 1 then 2*n + second n z.1.val else
    4*n + third n u z.1.val, by
      have h₀ := first_lt z.1.isLt
      have h₁ := second_lt z.1.isLt
      have h₂ := third_lt hu z.1.isLt
      split_ifs <;> omega⟩

theorem cell_inj (hu : u < n) : Function.Injective (cell hu) := by
  rintro ⟨x,s⟩ ⟨y,t⟩ he
  have h := congrArg Fin.val he
  change (if s.val = 0 then first n x.val else
    if s.val = 1 then 2*n + second n x.val else 4*n + third n u x.val) =
    (if t.val = 0 then first n y.val else
    if t.val = 1 then 2*n + second n y.val else 4*n + third n u y.val) at h
  have hx := first_lt x.isLt
  have hy := first_lt y.isLt
  have hx' := second_lt x.isLt
  have hy' := second_lt y.isLt
  have h₀ := first_inj x.isLt y.isLt
  have h₁ := second_inj x.isLt y.isLt
  have h₂ := third_inj hu x.isLt y.isLt
  apply Prod.ext
  · change x = y
    apply Fin.ext
    split_ifs at h <;> omega
  · change s = t
    apply Fin.ext
    split_ifs at h <;> omega

def Block (a m : ℕ) : Prop :=
  ∃ f : (Fin m × Fin 3) ≃ Fin (3*m), ∀ x : Fin m,
    Nat.Prime (∑ s : Fin 3, (2*(a+(f (x,s)).val)+1))

theorem tail_block (hu : u < n) {a p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hl : p + 2*u + 1 = 6*a+18*n) (hh : q = p+2*n) :
    Block a (2*n) := by
  have hb : Function.Bijective (cell hu) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    exact ⟨cell_inj hu, by simp [Nat.mul_comm]⟩
  refine ⟨Equiv.ofBijective (cell hu) hb, fun x => ?_⟩
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change Nat.Prime (2*(a + first n x.val)+1 +
    (2*(a + (2*n + second n x.val))+1 + (2*(a + (4*n + third n u x.val))+1 + 0)))
  rcases row_sum hu x.isLt with hlo | hhi
  · convert hp using 1
    omega
  · convert hq using 1
    omega

-- Gluing follows the two-block argument by ElonSG and its Lean formulation
-- by auricautolive-cell, Lean4Human 295F issue 2, comments 7722872733 and 7723068327.
theorem glue {m d : ℕ} (h₁ : Block 0 m) (h₂ : Block (3*m) d) : Block 0 (m+d) := by
  obtain ⟨f, hf⟩ := h₁
  obtain ⟨g, hg⟩ := h₂
  have hsize : 3*m + 3*d = 3*(m+d) := by omega
  let h : Fin (m+d) × Fin 3 ≃ Fin (3*(m+d)) :=
    (finSumFinEquiv.symm.prodCongr (Equiv.refl _)).trans
      ((Equiv.sumProdDistrib _ _ _).trans
      ((f.sumCongr g).trans (finSumFinEquiv.trans (finCongr hsize))))
  refine ⟨h, fun i => ?_⟩
  refine Fin.addCases (m := m) (n := d) ?_ ?_ i
  · intro j
    have hv (s : Fin 3) : (h (Fin.castAdd d j,s)).val = (f (j,s)).val := by
      simp [h, Equiv.sumProdDistrib]
    simpa only [hv] using hf j
  · intro j
    have hv (s : Fin 3) : (h (Fin.natAdd m j,s)).val = 3*m + (g (j,s)).val := by
      simp [h, Equiv.sumProdDistrib]
    simpa only [hv, Nat.zero_add] using hg j

def Interval : Prop :=
  ∀ x : ℕ, 3280 ≤ x → ∃ p : ℕ, Nat.Prime p ∧ x < p ∧ 128*p ≤ 129*x

theorem choose_pair (hint : Interval) {k : ℕ} (hk : 328 ≤ k) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
      2 < p ∧ p < q ∧ q-p+2 ≤ k ∧
      p + 9*(q-p) < 18*k ∧ 18*k < q + 9*(q-p) := by
  obtain ⟨p, hp, ha, hb⟩ := hint (10*k) (by omega)
  obtain ⟨q, hq, hc, hd⟩ := hint ((18*k+9*p)/10) (by omega)
  exact ⟨p,q,hp,hq,by omega,by omega,by omega,by omega,by omega⟩

theorem extend {k p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (h₂ : 2 < p) (hlt : p < q) (hsize : q-p ≤ k)
    (hl : p + 9*(q-p) < 18*k) (hr : 18*k < q + 9*(q-p))
    (hprev : Block 0 (k-(q-p))) : Block 0 k := by
  obtain ⟨b, hb⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨c, hc⟩ := hq.odd_of_ne_two (by omega)
  let t := c-b
  let m := k-(q-p)
  let e := (18*k-9*(q-p)-p-1)/2
  have ht : q = p + 2*t := by unfold t; omega
  have he : e < t := by unfold e t; omega
  have hm : p + 2*e + 1 = 6*(3*m) + 18*t := by unfold e m t; omega
  have htail := tail_block he hp hq hm ht
  have hout := glue hprev htail
  rwa [show k-(q-p)+2*t = k by omega] at hout

theorem all_of_interval (hint : Interval)
    (base : ∀ k : ℕ, 2 ≤ k → k < 328 → Block 0 k) :
    ∀ k : ℕ, 2 ≤ k → Block 0 k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro h₂
    by_cases hs : k < 328
    · exact base k h₂ hs
    obtain ⟨p,q,hp,hq,hp₂,hlt,hsize,hl,hr⟩ := choose_pair hint (by omega : 328 ≤ k)
    exact extend hp hq hp₂ hlt (by omega) hl hr (ih _ (by omega) (by omega))

end OddTail
