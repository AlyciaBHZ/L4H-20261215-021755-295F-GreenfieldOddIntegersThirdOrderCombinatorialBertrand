import GreenfieldTail

namespace OddTail

-- Every composite in the table has a nontrivial common divisor with 633!.
theorem smallPrime {p : ℕ} (hp : 2 ≤ p ∧ p < 634*634 ∧
    Nat.gcd p (Nat.factorial 633) = 1) : Nat.Prime p := by
  refine Nat.prime_def_le_sqrt.mpr ⟨hp.1, ?_⟩
  intro m hm hmp hd
  have h : Nat.sqrt p < 634 := Nat.sqrt_lt.mpr hp.2.1
  have hd' := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega : 0 < m) (by omega : m ≤ 633))
  rw [hp.2.2, Nat.dvd_one] at hd'
  omega

def Spans (a b : ℕ) : Prop :=
  ∀ x : ℕ, a ≤ x → x < b → ∃ p : ℕ, Nat.Prime p ∧ x < p ∧ 128*p ≤ 129*x

def chain : ℕ → ℕ → List ℕ → Bool
  | a, b, [] => decide (b ≤ a)
  | a, b, p::ps => decide (2 ≤ p ∧ p < 634*634 ∧
      Nat.gcd p (Nat.factorial 633) = 1) && decide (128*p ≤ 129*a) && chain p b ps

theorem soundChain (a b : ℕ) (ps : List ℕ) (h : chain a b ps = true) : Spans a b := by
  induction ps generalizing a with
  | nil =>
    simp only [chain, decide_eq_true_eq] at h
    intro x hx hlt
    omega
  | cons p ps ih =>
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at h
    intro x hx hlt
    by_cases hxp : x < p
    · exact ⟨p, smallPrime h.1.1, hxp, by omega⟩
    · exact ih p h.2 x (by omega) hlt

theorem joinSpan {a b c : ℕ} (l : Spans a b) (r : Spans b c) : Spans a c := by
  intro x hx ht
  by_cases h : x < b
  · exact l x hx h
  · exact r x (by omega) ht

set_option maxRecDepth 4096

private theorem chain0 : Spans 3280 3821 :=
  soundChain _ _ [3301, 3323, 3347, 3373, 3391, 3413, 3433, 3457, 3469, 3491, 3517, 3541, 3559, 3583, 3607, 3631, 3659, 3677, 3701, 3727, 3739, 3767, 3793, 3821] (by decide +kernel)

private theorem chain24 : Spans 3821 4457 :=
  soundChain _ _ [3847, 3877, 3907, 3931, 3947, 3967, 3989, 4019, 4049, 4079, 4099, 4129, 4159, 4177, 4201, 4231, 4261, 4289, 4297, 4327, 4357, 4391, 4423, 4457] (by decide +kernel)

private theorem chain48 : Spans 4457 5189 :=
  soundChain _ _ [4483, 4517, 4549, 4583, 4603, 4637, 4673, 4703, 4733, 4759, 4793, 4817, 4831, 4861, 4889, 4919, 4957, 4993, 5023, 5059, 5087, 5119, 5153, 5189] (by decide +kernel)

private theorem chain72 : Spans 5189 6053 :=
  soundChain _ _ [5227, 5261, 5297, 5333, 5351, 5387, 5419, 5449, 5483, 5521, 5563, 5591, 5623, 5659, 5701, 5743, 5783, 5827, 5869, 5903, 5939, 5981, 6011, 6053] (by decide +kernel)

private theorem chain96 : Spans 6053 7121 :=
  soundChain _ _ [6091, 6133, 6173, 6221, 6269, 6317, 6361, 6397, 6427, 6473, 6521, 6571, 6619, 6661, 6709, 6761, 6803, 6841, 6883, 6917, 6971, 7019, 7069, 7121] (by decide +kernel)

private theorem chain120 : Spans 7121 8389 :=
  soundChain _ _ [7159, 7213, 7253, 7309, 7351, 7393, 7433, 7489, 7547, 7603, 7649, 7703, 7759, 7817, 7877, 7937, 7993, 8053, 8111, 8171, 8233, 8297, 8353, 8389] (by decide +kernel)

private theorem chain144 : Spans 8389 9941 :=
  soundChain _ _ [8447, 8501, 8563, 8629, 8693, 8753, 8821, 8887, 8951, 9013, 9067, 9137, 9203, 9257, 9323, 9391, 9463, 9533, 9601, 9661, 9733, 9803, 9871, 9941] (by decide +kernel)

private theorem chain168 : Spans 9941 11743 :=
  soundChain _ _ [10009, 10079, 10151, 10223, 10301, 10369, 10433, 10513, 10589, 10667, 10739, 10799, 10883, 10957, 11027, 11113, 11197, 11279, 11353, 11437, 11519, 11597, 11681, 11743] (by decide +kernel)

private theorem chain192 : Spans 11743 13967 :=
  soundChain _ _ [11833, 11923, 12011, 12101, 12163, 12253, 12347, 12437, 12527, 12619, 12713, 12809, 12907, 13007, 13103, 13187, 13267, 13367, 13469, 13567, 13669, 13763, 13859, 13967] (by decide +kernel)

private theorem chain216 : Spans 13967 16619 :=
  soundChain _ _ [14071, 14177, 14281, 14389, 14489, 14593, 14699, 14813, 14923, 15031, 15139, 15241, 15359, 15473, 15583, 15683, 15803, 15923, 16033, 16141, 16267, 16381, 16493, 16619] (by decide +kernel)

private theorem chain240 : Spans 16619 19819 :=
  soundChain _ _ [16747, 16871, 16993, 17123, 17239, 17359, 17491, 17627, 17761, 17891, 18013, 18149, 18289, 18427, 18553, 18691, 18803, 18947, 19087, 19231, 19381, 19531, 19681, 19819] (by decide +kernel)

private theorem chain264 : Spans 19819 23689 :=
  soundChain _ _ [19973, 20129, 20269, 20411, 20563, 20719, 20879, 21031, 21193, 21347, 21503, 21661, 21821, 21991, 22159, 22307, 22481, 22651, 22817, 22993, 23167, 23339, 23509, 23689] (by decide +kernel)

private theorem chain288 : Spans 23689 28403 :=
  soundChain _ _ [23873, 24049, 24229, 24413, 24593, 24781, 24971, 25163, 25357, 25541, 25733, 25933, 26119, 26321, 26513, 26717, 26921, 27127, 27337, 27541, 27751, 27967, 28183, 28403] (by decide +kernel)

private theorem chain312 : Spans 28403 34061 :=
  soundChain _ _ [28621, 28843, 29063, 29287, 29501, 29723, 29947, 30169, 30403, 30637, 30871, 31091, 31333, 31573, 31817, 32063, 32309, 32561, 32803, 33053, 33311, 33569, 33829, 34061] (by decide +kernel)

private theorem chain336 : Spans 34061 40787 :=
  soundChain _ _ [34327, 34591, 34849, 35117, 35381, 35617, 35879, 36151, 36433, 36713, 36997, 37277, 37567, 37853, 38119, 38393, 38677, 38977, 39251, 39551, 39857, 40163, 40471, 40787] (by decide +kernel)

private theorem chain360 : Spans 40787 48907 :=
  soundChain _ _ [41081, 41399, 41719, 42043, 42359, 42689, 43019, 43331, 43669, 43997, 44293, 44633, 44971, 45319, 45673, 46027, 46381, 46727, 47087, 47441, 47809, 48179, 48541, 48907] (by decide +kernel)

private theorem chain384 : Spans 48907 58613 :=
  soundChain _ _ [49279, 49663, 50047, 50423, 50789, 51169, 51563, 51949, 52321, 52727, 53129, 53527, 53939, 54347, 54767, 55171, 55589, 56009, 56443, 56873, 57301, 57737, 58171, 58613] (by decide +kernel)

private theorem chain408 : Spans 58613 70393 :=
  soundChain _ _ [59069, 59513, 59971, 60427, 60899, 61363, 61837, 62311, 62791, 63281, 63773, 64271, 64763, 65267, 65761, 66271, 66763, 67273, 67789, 68311, 68821, 69341, 69877, 70393] (by decide +kernel)

private theorem chain432 : Spans 70393 84631 :=
  soundChain _ _ [70937, 71483, 72031, 72577, 73141, 73709, 74279, 74857, 75437, 76003, 76579, 77171, 77773, 78367, 78979, 79589, 80209, 80833, 81463, 82073, 82699, 83341, 83987, 84631] (by decide +kernel)

private theorem chain456 : Spans 84631 101771 :=
  soundChain _ _ [85259, 85909, 86579, 87253, 87931, 88609, 89293, 89989, 90679, 91387, 92083, 92801, 93523, 94253, 94961, 95701, 96443, 97187, 97943, 98689, 99439, 100213, 100987, 101771] (by decide +kernel)

private theorem chain480 : Spans 101771 122449 :=
  soundChain _ _ [102563, 103357, 104161, 104971, 105769, 106591, 107377, 108211, 109049, 109897, 110753, 111611, 112481, 113359, 114229, 115117, 116009, 116911, 117811, 118717, 119633, 120563, 121501, 122449] (by decide +kernel)

private theorem chain504 : Spans 122449 147391 :=
  soundChain _ _ [123401, 124363, 125329, 126307, 127291, 128273, 129263, 130267, 131267, 132287, 133319, 134359, 135403, 136453, 137519, 138587, 139663, 140741, 141833, 142939, 144037, 145139, 146249, 147391] (by decide +kernel)

private theorem chain528 : Spans 147391 177347 :=
  soundChain _ _ [148537, 149689, 150847, 152017, 153191, 154387, 155593, 156799, 158017, 159233, 160453, 161683, 162937, 164209, 165479, 166741, 168043, 169343, 170647, 171947, 173273, 174617, 175979, 177347] (by decide +kernel)

private theorem chain552 : Spans 177347 213523 :=
  soundChain _ _ [178697, 180077, 181459, 182867, 184291, 185723, 187171, 188633, 190097, 191579, 193073, 194581, 196087, 197609, 199151, 200699, 202243, 203821, 205399, 206993, 208609, 210233, 211873, 213523] (by decide +kernel)

private theorem chain576 : Spans 213523 257099 :=
  soundChain _ _ [215191, 216859, 218551, 220243, 221957, 223681, 225427, 227177, 228929, 230693, 232487, 234293, 236111, 237929, 239783, 241651, 243533, 245419, 247309, 249233, 251179, 253133, 255107, 257099] (by decide +kernel)

private theorem chain600 : Spans 257099 309637 :=
  soundChain _ _ [259099, 261101, 263129, 265169, 267233, 269317, 271409, 273527, 275657, 277793, 279949, 282127, 284311, 286519, 288751, 290999, 293269, 295553, 297853, 300163, 302507, 304867, 307243, 309637] (by decide +kernel)

private theorem chain624 : Spans 309637 372901 :=
  soundChain _ _ [312047, 314467, 316919, 319391, 321851, 324361, 326881, 329431, 331999, 334561, 337153, 339769, 342421, 345089, 347779, 350459, 353179, 355937, 358711, 361511, 364333, 367163, 370021, 372901] (by decide +kernel)

private theorem chain648 : Spans 372901 399793 :=
  soundChain _ _ [375799, 378733, 381673, 384641, 387641, 390653, 393697, 396733, 399793] (by decide +kernel)

theorem smallIntervals : Spans 3280 399793 :=
  (joinSpan (joinSpan (joinSpan (joinSpan chain0 (joinSpan chain24 chain48)) (joinSpan (joinSpan chain72 chain96) (joinSpan chain120 chain144))) (joinSpan (joinSpan chain168 (joinSpan chain192 chain216)) (joinSpan (joinSpan chain240 chain264) (joinSpan chain288 chain312)))) (joinSpan (joinSpan (joinSpan chain336 (joinSpan chain360 chain384)) (joinSpan (joinSpan chain408 chain432) (joinSpan chain456 chain480))) (joinSpan (joinSpan chain504 (joinSpan chain528 chain552)) (joinSpan (joinSpan chain576 chain600) (joinSpan chain624 chain648)))))

def LargeInterval : Prop :=
  ∀ x : ℕ, 396738 ≤ x → ∃ p : ℕ, Nat.Prime p ∧ x < p ∧ 128*p ≤ 129*x

theorem interval_of_large (h : LargeInterval) : Interval := by
  intro x hx
  by_cases hlarge : 396738 ≤ x
  · exact h x hlarge
  · exact smallIntervals x hx (by omega)

#print axioms interval_of_large

end OddTail
