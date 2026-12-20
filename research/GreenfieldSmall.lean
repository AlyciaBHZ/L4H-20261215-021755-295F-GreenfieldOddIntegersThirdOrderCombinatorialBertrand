import GreenfieldTail

namespace OddTail

private theorem fromRows {m : ℕ} (f : Fin m × Fin 3 → Fin (3*m))
    (hi : ∀ i j, f i = f j → i = j)
    (hp : ∀ i, Nat.Prime (2*((f (i,0)).val + (f (i,1)).val + (f (i,2)).val)+3)) :
    Block 0 m := by
  have hb : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    exact ⟨fun {i j} => hi i j, by simp [Nat.mul_comm]⟩
  refine ⟨Equiv.ofBijective f hb, fun i => ?_⟩
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change Nat.Prime (2*(0+(f (i,0)).val)+1 + (2*(0+(f (i,1)).val)+1 +
    (2*(0+(f (i,2)).val)+1 + 0)))
  convert hp i using 1
  omega

theorem emptyBlock : Block 0 0 := by
  let _ : IsEmpty (Fin (3*0)) := inferInstanceAs (IsEmpty (Fin 0))
  refine ⟨Equiv.equivOfIsEmpty _ _, fun i => Fin.elim0 i⟩

theorem two : Block 0 2 := by
  apply fromRows (fun x => ![![0,1,4], ![2,3,5]] x.1 x.2)
  · decide +kernel
  · decide +kernel

theorem three : Block 0 3 := by
  apply fromRows (fun x => ![![0,1,3], ![2,4,7], ![5,6,8]] x.1 x.2)
  · decide +kernel
  · decide +kernel

theorem four : Block 0 4 := by
  apply fromRows (fun x => ![![0,1,3], ![2,4,7], ![5,6,9], ![8,10,11]] x.1 x.2)
  · decide +kernel
  · decide +kernel

abbrev Cert (p : ℕ) : Prop :=
  (p ≤ 79 ∧ p.Prime) ∨ (2 ≤ p ∧ p < 80*80 ∧ Nat.gcd p (Nat.factorial 79) = 1)

theorem certPrime {p : ℕ} (hp : Cert p) : p.Prime := by
  rcases hp with hp | hp
  · exact hp.2
  refine Nat.prime_def_le_sqrt.mpr ⟨hp.1, ?_⟩
  intro m hm hmp hd
  have h : Nat.sqrt p < 80 := Nat.sqrt_lt.mpr hp.2.1
  have hd' := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega : 0 < m) (by omega : m ≤ 79))
  rw [hp.2.2, Nat.dvd_one] at hd'
  omega

abbrev Good (k p q : ℕ) : Prop :=
  Cert p ∧ Cert q ∧ 2 < p ∧ p < q ∧ q-p ≤ k ∧ k-(q-p) ≠ 1 ∧
    p+9*(q-p) < 18*k ∧ 18*k < q+9*(q-p)

def test : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | k, (p,q)::l => decide (Good k p q) && test (k+1) l

def Covered (a b : ℕ) : Prop := ∀ k, a ≤ k → k < b → ∃ p q, Good k p q

theorem checked (l : List (ℕ × ℕ)) (a : ℕ) (hc : test a l = true) :
    Covered a (a+l.length) := by
  induction l generalizing a with
  | nil =>
    intro k hk ht
    simp only [List.length_nil] at ht
    omega
  | cons x l ih =>
    rcases x with ⟨p,q⟩
    simp only [test, Bool.and_eq_true, decide_eq_true_eq] at hc
    intro k hk ht
    by_cases he : k = a
    · subst k
      exact ⟨p,q,hc.1⟩
    rw [List.length_cons] at ht
    exact ih (a+1) hc.2 k (by omega) (by omega)

theorem combine {a b c : ℕ} (l : Covered a b) (r : Covered b c) : Covered a c := by
  intro k hk ht
  by_cases h : k < b
  · exact l k hk h
  · exact r k (by omega) ht

private theorem segment5 : Covered 5 21 :=
  checked [
    (71,73),
    (53,59),
    (107,109),
    (71,79),
    (103,109),
    (101,109),
    (179,181),
    (197,199),
    (139,149),
    (193,199),
    (191,199),
    (269,271),
    (251,257),
    (229,239),
    (263,271),
    (251,263)] 5 (by decide +kernel)

private theorem segment21 : Covered 21 37 :=
  checked [
    (283,293),
    (281,293),
    (239,257),
    (373,379),
    (431,433),
    (389,397),
    (367,379),
    (431,439),
    (449,457),
    (521,523),
    (503,509),
    (467,479),
    (499,509),
    (557,563),
    (571,577),
    (593,599)] 21 (by decide +kernel)

private theorem segment37 : Covered 37 53 :=
  checked [
    (607,613),
    (557,571),
    (647,653),
    (601,613),
    (643,653),
    (683,691),
    (701,709),
    (733,739),
    (751,757),
    (809,811),
    (827,829),
    (691,709),
    (823,829),
    (881,883),
    (809,821),
    (877,883)] 37 (by decide +kernel)

private theorem segment53 : Covered 53 69 :=
  checked [
    (739,761),
    (877,887),
    (911,919),
    (929,937),
    (971,977),
    (929,941),
    (983,991),
    (1061,1063),
    (919,937),
    (1021,1031),
    (1061,1069),
    (1097,1103),
    (1151,1153),
    (1109,1117),
    (1091,1103),
    (1051,1069)] 53 (by decide +kernel)

private theorem segment69 : Covered 69 85 :=
  checked [
    (1187,1193),
    (1151,1163),
    (1223,1229),
    (1277,1279),
    (1201,1213),
    (1277,1283),
    (1291,1297),
    (1289,1297),
    (1291,1301),
    (1289,1301),
    (1367,1373),
    (1307,1321),
    (1303,1319),
    (1361,1373),
    (1399,1409),
    (1453,1459)] 69 (by decide +kernel)

private theorem segment85 : Covered 85 101 :=
  checked [
    (1451,1459),
    (1493,1499),
    (1471,1481),
    (1489,1499),
    (1543,1549),
    (1511,1523),
    (1619,1621),
    (1601,1607),
    (1601,1609),
    (1613,1621),
    (1597,1609),
    (1609,1621),
    (1607,1621),
    (1601,1619),
    (1609,1627),
    (1741,1747)] 85 (by decide +kernel)

private theorem segment101 : Covered 101 117 :=
  checked [
    (1723,1733),
    (1777,1783),
    (1741,1753),
    (1777,1787),
    (1871,1873),
    (1789,1801),
    (1867,1873),
    (1871,1879),
    (1907,1913),
    (1861,1873),
    (1889,1901),
    (1997,1999),
    (1861,1879),
    (1993,1999),
    (2011,2017),
    (1993,2003)] 101 (by decide +kernel)

private theorem segment117 : Covered 117 133 :=
  checked [
    (2087,2089),
    (2029,2039),
    (2083,2089),
    (2141,2143),
    (2069,2081),
    (2137,2143),
    (2099,2111),
    (2153,2161),
    (2131,2143),
    (2129,2143),
    (2267,2269),
    (2111,2131),
    (2267,2273),
    (2281,2287),
    (2339,2341),
    (2237,2251)] 117 (by decide +kernel)

private theorem segment133 : Covered 133 149 :=
  checked [
    (2281,2293),
    (2333,2341),
    (2371,2377),
    (2393,2399),
    (2411,2417),
    (2389,2399),
    (2333,2351),
    (2411,2423),
    (2459,2467),
    (2447,2459),
    (2399,2417),
    (2459,2473),
    (2591,2593),
    (2549,2557),
    (2531,2543),
    (2411,2437)] 133 (by decide +kernel)

private theorem segment149 : Covered 149 165 :=
  checked [
    (2609,2617),
    (2521,2539),
    (2609,2621),
    (2677,2683),
    (2591,2609),
    (2713,2719),
    (2711,2719),
    (2789,2791),
    (2731,2741),
    (2729,2741),
    (2789,2797),
    (2753,2767),
    (2789,2801),
    (2843,2851),
    (2719,2741),
    (2897,2903)] 149 (by decide +kernel)

private theorem segment165 : Covered 165 181 :=
  checked [
    (2837,2851),
    (2969,2971),
    (2897,2909),
    (2861,2879),
    (2963,2971),
    (2857,2879),
    (2939,2953),
    (3001,3011),
    (3041,3049),
    (2953,2971),
    (3037,3049),
    (3049,3061),
    (3167,3169),
    (3109,3119),
    (3163,3169),
    (3181,3187)] 165 (by decide +kernel)

private theorem segment181 : Covered 181 197 :=
  checked [
    (3203,3209),
    (3257,3259),
    (3221,3229),
    (3253,3259),
    (3251,3259),
    (3329,3331),
    (3307,3313),
    (3257,3271),
    (3323,3331),
    (3301,3313),
    (3319,3331),
    (3361,3371),
    (3359,3371),
    (3359,3373),
    (3343,3361),
    (3449,3457)] 181 (by decide +kernel)

private theorem segment197 : Covered 197 213 :=
  checked [
    (3527,3529),
    (3491,3499),
    (3527,3533),
    (3581,3583),
    (3539,3547),
    (3517,3529),
    (3527,3541),
    (3617,3623),
    (3671,3673),
    (3613,3623),
    (3671,3677),
    (3631,3643),
    (3623,3637),
    (3701,3709),
    (3719,3727),
    (3761,3767)] 197 (by decide +kernel)

private theorem segment213 : Covered 213 229 :=
  checked [
    (3761,3769),
    (3797,3803),
    (3851,3853),
    (3793,3803),
    (3847,3853),
    (3761,3779),
    (3779,3797),
    (3881,3889),
    (3923,3929),
    (3923,3931),
    (3919,3929),
    (3917,3929),
    (3931,3943),
    (4049,4051),
    (4013,4021),
    (3989,4001)] 213 (by decide +kernel)

private theorem segment229 : Covered 229 245 :=
  checked [
    (4049,4057),
    (4007,4021),
    (4003,4019),
    (4157,4159),
    (4079,4091),
    (4153,4159),
    (4027,4049),
    (4229,4231),
    (4211,4217),
    (4211,4219),
    (4139,4157),
    (4133,4153),
    (4283,4289),
    (4337,4339),
    (4259,4271),
    (4259,4273)] 229 (by decide +kernel)

private theorem segment245 : Covered 245 261 :=
  checked [
    (4283,4297),
    (4349,4357),
    (4391,4397),
    (4261,4283),
    (4349,4363),
    (4481,4483),
    (4409,4421),
    (4517,4519),
    (4391,4409),
    (4513,4519),
    (4481,4493),
    (4513,4523),
    (4507,4519),
    (4463,4483),
    (4583,4591),
    (4547,4561)] 245 (by decide +kernel)

private theorem segment261 : Covered 261 277 :=
  checked [
    (4643,4649),
    (4657,4663),
    (4639,4649),
    (4637,4649),
    (4651,4663),
    (4679,4691),
    (4787,4789),
    (4751,4759),
    (4783,4789),
    (4651,4673),
    (4783,4793),
    (4787,4799),
    (4801,4813),
    (4799,4813),
    (4931,4933),
    (4799,4817)] 261 (by decide +kernel)

private theorem segment277 : Covered 277 293 :=
  checked [
    (4967,4969),
    (4909,4919),
    (4967,4973),
    (5021,5023),
    (5003,5009),
    (5003,5011),
    (4999,5009),
    (4999,5011),
    (5051,5059),
    (5039,5051),
    (5107,5113),
    (5021,5039),
    (5147,5153),
    (5101,5113),
    (5099,5113),
    (5081,5099)] 277 (by decide +kernel)

private theorem segment293 : Covered 293 309 :=
  checked [
    (5179,5189),
    (5153,5167),
    (5197,5209),
    (5273,5279),
    (5273,5281),
    (5147,5171),
    (5209,5227),
    (5153,5179),
    (5323,5333),
    (5417,5419),
    (5279,5297),
    (5413,5419),
    (5431,5437),
    (5333,5351),
    (5471,5477),
    (5471,5479)] 293 (by decide +kernel)

private theorem segment309 : Covered 309 325 :=
  checked [
    (5399,5417),
    (5521,5527),
    (5519,5527),
    (5557,5563),
    (5519,5531),
    (5573,5581),
    (5651,5653),
    (5569,5581),
    (5647,5653),
    (5651,5659),
    (5683,5689),
    (5741,5743),
    (5683,5693),
    (5737,5743),
    (5741,5749),
    (5639,5659)] 309 (by decide +kernel)

private theorem segment325 : Covered 325 328 :=
  checked [
    (5737,5749),
    (5849,5851),
    (5867,5869)] 325 (by decide +kernel)

theorem table : Covered 5 328 :=
  (combine (combine (combine (combine (combine segment5 segment21) (combine segment37 segment53)) (combine (combine segment69 segment85) (combine segment101 segment117))) (combine (combine (combine segment133 segment149) (combine segment165 segment181)) (combine (combine segment197 segment213) (combine segment229 segment245)))) (combine (combine (combine segment261 segment277) (combine segment293 segment309)) segment325))

theorem finite : ∀ k : ℕ, 2 ≤ k → k < 328 → Block 0 k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk ht
    by_cases h : k < 5
    · interval_cases k
      · exact two
      · exact three
      · exact four
    obtain ⟨p,q,hp,hq,h₂,hlt,hsize,hne,hl,hr⟩ := table k (by omega) ht
    apply extend (certPrime hp) (certPrime hq) h₂ hlt hsize hl hr
    by_cases he : k-(q-p) = 0
    · rw [he]
      exact emptyBlock
    · exact ih _ (by omega) (by omega) (by omega)

theorem fromInterval (hint : Interval) : ∀ k : ℕ, 2 ≤ k → Block 0 k :=
  all_of_interval hint finite

#print axioms fromInterval

end OddTail
