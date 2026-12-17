import LocalOdd

/- The auxiliary error calculus below is adapted from Erdos364.JetWild.
The dyadic lift uses the equation for (z^6-1)/2 and does not require
both neighbours of the centre to be powerful. -/
namespace Erdos137.Relative
open Erdos364 Erdos364.Jet Erdos364.Directions IsUltrametricDist Polynomial
variable {K L : Type*} [NormedField K] [NormedField L]
  [IsUltrametricDist K] [IsUltrametricDist L]
  {J : Jet K L} {x y r z : K} {u v : L} {a b : ℝ}

/-- A relative error estimate for a jet and a proposed linear term. -/
private def Precision (J : Jet K L) (x : K) (u : L) (a : ℝ) :=
  ‖x‖ ≤ a ∧ ‖J.D x-u‖ ≤ a

omit [IsUltrametricDist K] [IsUltrametricDist L] in
private lemma Precision.self (J : Jet K L) (x : K) : Precision J x (J.D x) ‖x‖ :=
  ⟨le_rfl,by rw [sub_self,norm_zero]; exact norm_nonneg _⟩

omit [IsUltrametricDist K] [IsUltrametricDist L] in
private lemma Precision.mono (h : Precision J x u a) (hab : a ≤ b) : Precision J x u b :=
  ⟨h.1.trans hab,h.2.trans hab⟩

omit [IsUltrametricDist K] in
private lemma add_cap {s t : L} (hs : ‖s‖ ≤ a) (ht : ‖t‖ ≤ a) : ‖s+t‖ ≤ a :=
  (norm_add_le_max s t).trans (max_le hs ht)

private lemma Precision.add (hx : Precision J x u a) (hy : Precision J y v a) :
    Precision J (x+y) (u+v) a := by
  refine ⟨add_cap hx.1 hy.1,?_⟩
  have h := (J.add x y).trans (max_le hx.1 hy.1)
  convert add_cap (add_cap h hx.2) hy.2 using 2
  ring

omit [IsUltrametricDist K] in
private lemma Precision.mul (hx : Precision J x u a) (hy : Precision J y v b) :
    Precision J (x*y) (J.f x*v+J.f y*u) (a*b) := by
  have ha := (norm_nonneg _).trans hx.1
  have hb := (norm_nonneg _).trans hy.1
  have hxy := mul_le_mul hx.1 hy.1 (norm_nonneg _) ha
  have hx' : ‖J.f x * (J.D y-v)‖ ≤ a*b := by
    rw [norm_mul,J.iso]
    exact mul_le_mul hx.1 hy.2 (norm_nonneg _) ha
  have hy' : ‖J.f y * (J.D x-u)‖ ≤ a*b := by
    rw [norm_mul,J.iso,mul_comm a b]
    exact mul_le_mul hy.1 hx.2 (norm_nonneg _) hb
  refine ⟨by rwa [norm_mul],?_⟩
  convert add_cap (add_cap ((J.mul x y).trans hxy) hx') hy' using 2
  ring

omit [IsUltrametricDist K] in
private lemma Precision.recover (hx : Precision J x u a) (hd : ‖J.D x‖ ≤ a) : ‖u‖ ≤ a := by
  have h := add_cap hd (show ‖-(J.D x-u)‖ ≤ a by rw [norm_neg]; exact hx.2)
  simpa using h
variable [CharZero K] {n : ℕ} {I : K}

omit [CharZero K] in
private lemma squareControl (h : ‖J.D (x^2)‖ ≤ ‖x^2‖) :
    ‖J.D x‖*‖(2:K)‖ ≤ ‖x‖ := by
  by_cases h0 : x = 0
  · simp [h0,J.D_zero]
  have q := (Precision.self J x).mul (Precision.self J x)
  rw [← sq,← sq,← norm_pow,← two_mul] at q
  have hh := q.recover h
  have e : J.f 2 = 2 := by rw [show (2:K) = 1+1 by ring,map_add,map_one]; ring
  rw [norm_mul,← e,J.iso,norm_mul,J.iso,norm_pow,sq] at hh
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr h0)
  convert hh using 1
  ring

private lemma twoSmall (h : ‖(2:K)‖ < 1) {x : K} (hx : ‖x*(x+2)‖ ≤ ‖(2:K)‖^2) :
    ‖x‖ ≤ ‖(2:K)‖ := by
  by_contra! hg
  rw [norm_mul,norm_add_eq_max_of_norm_ne_norm hg.ne',max_eq_left hg.le,← sq] at hx
  exact (not_lt_of_ge hx) (pow_lt_pow_left₀ hg (norm_nonneg _) (by decide))

theorem evenSixth (hp : ‖(2:K)‖ < 1) (hd : 2 ∣ n)
    (hgi : J.Good I) (hz : ‖z‖ = 1) (he : z^12-1 = 2*I*n*z^6) :
    ∃ y : K, J.Good y ∧ z^6-1 = 2*y := by
  obtain ⟨b,hb⟩ := hd
  rw [hb,Nat.cast_mul,Nat.cast_ofNat] at he
  let c := I*(b:K)
  have hc : J.Good c := hgi.mul (show J.Good (b:K) from natCast_mem J.integral _)
  have hA : (z^6-1)*(z^6-1+2) = (2:K)^2*(c*z^6) := by
    unfold c
    linear_combination he
  have hm : ‖z^6-1‖ ≤ ‖(2:K)‖ := by
    apply twoSmall hp
    rw [hA,norm_mul,norm_pow,norm_mul,norm_pow,hz,one_pow,mul_one]
    exact mul_le_of_le_one_right (by positivity) hc.1
  let y := (z^6-1)/2
  have hy : z^6-1 = 2*y := by unfold y; ring
  have hyl : ‖y‖ ≤ 1 := by
    unfold y
    rw [norm_div,div_le_one (norm_pos_iff.mpr (by norm_num))]
    exact hm
  let Q : K[X] := X^2+X-C c*(X+X+1)
  have hQ : eval y Q = 0 := by
    simp [Q]
    rw [hy,show z^6 = 2*y+1 by linear_combination hy] at hA
    linear_combination hA/4
  have hder : ‖eval y (derivative Q)‖ = 1 := by
    have hl : ‖2*(y + -c)‖ < ‖(1:K)‖ := by
      rw [norm_mul,norm_one]
      exact (mul_le_of_le_one_right (norm_nonneg _) (plus hyl hc.neg.1)).trans_lt hp
    rw [show eval y (derivative Q) = 2*(y + -c)+1 by simp [Q,derivative_pow]; ring,
      norm_add_eq_max_of_norm_ne_norm hl.ne,max_eq_right hl.le,norm_one]
  exact ⟨y,good_root hyl hQ hder (X^2+X-C (⟨c,hc⟩:J.integral)*(X+X+1)) (by simp [Q]),hy⟩

theorem dyadicLift (hr : r^2 = 3) (hg : J.Good r) (hp : ‖(2:K)‖ < 1)
    (hz : ‖z‖ = 1) (hy : J.Good y) (he : z^6-1 = 2*y) : J.Good z := by
  let w := z^3-1
  have hw : w^2+2*w = 2*y := by unfold w; linear_combination he
  have hwl : ‖w‖ ≤ 1 := by
    unfold w
    rw [sub_eq_add_neg]
    exact plus (by rw [norm_pow,hz,one_pow]) (by simp)
  have hw2 : ‖w‖^2 ≤ ‖(2:K)‖ := by
    rw [← norm_pow,show w^2 = 2*(y + -w) by linear_combination hw,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (plus hy.1 (by rwa [norm_neg]))
  have p2 : Precision J 2 0 ‖(2:K)‖ := ⟨le_rfl, by rw [sub_zero]; exact dyadic hr hg⟩
  have pw := Precision.self J w
  have hh := ((pw.mul pw).mono (by rw [← sq]; exact hw2)).add
    ((p2.mul pw).mono (mul_le_of_le_one_right (norm_nonneg _) hwl))
  rw [← sq,hw,mul_zero,add_zero] at hh
  have hb := hh.recover (small_mul le_rfl (dyadic hr hg) hy)
  have hf : J.f w * J.D w + J.f w * J.D w + J.f 2 * J.D w =
      J.f 2 * J.f (z^3) * J.D w := by
    rw [show z^3 = w+1 by unfold w; ring,map_add,map_one,map_ofNat]
    ring
  rw [hf,norm_mul,norm_mul,J.iso,J.iso,norm_pow,hz,one_pow,mul_one] at hb
  have hwg : J.Good w := ⟨hwl,by
    rw [sub_zero]
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr (by norm_num : (2:K) ≠ 0))
    rwa [mul_one]⟩
  have hz3 : J.Good (z^3) := by rw [show z^3=w+1 by unfold w; ring]; exact hwg.add J.good_one
  have h3 : ‖(3:K)‖ = 1 := by
    simpa using coprime_unit (by decide : Nat.Coprime 3 2) (show ‖((2:ℕ):K)‖ < 1 by simpa using hp)
  let P : K[X] := X^3-C (z^3)
  have hd : ‖eval z (derivative P)‖ = 1 := by
    simp [P,derivative_pow,norm_mul,norm_pow,h3,hz]
  exact good_root hz.le (show eval z P = 0 by simp [P]) hd
    (X^3-C (⟨z^3,hz3⟩:J.integral)) (by simp [P])

theorem atTwo (hnat : 1 < n) (hr : r^2 = 3) (hg : J.Good r) (hp : ‖(2:K)‖ < 1)
    (hi : I^2 = -1) (hgi : J.Good I) (he : z^12-1 = 2*I*n*z^6) :
    ‖z‖ = 1 ∧ ‖J.D z‖*(if 2 ∣ n then 1 else ‖(2:K)‖) ≤ 1 := by
  have hp' : ‖((2:ℕ):K)‖ < 1 := by simpa using hp
  have hn : J.Good n := natCast_mem J.integral _
  have htwo : J.Good 2 := ofNat_mem J.integral 2
  have hz := cover_unit ((htwo.mul hgi).mul hn).1 he
  refine ⟨hz,?_⟩
  split
  · rename_i hd
    obtain ⟨v,hv,he'⟩ := evenSixth hp hd hgi hz he
    simpa using (dyadicLift hr hg hp hz hv he').2
  · rename_i hd
    obtain ⟨u,hu,huy,_⟩ := auxiliary hnat hi he
    have hd4 : 2^2 ∣ (n-1)*(n+1) := by
      rw [sq]
      exact Nat.mul_dvd_mul (by omega) (by omega)
    have hsmall : ‖u‖ ≤ ‖(2:K)‖ := by simpa using etaBound hd4 hu
    have hsn := scalar_nat (J:=J) Nat.prime_two hp' zero_le_one le_rfl
      (by simpa using dyadic hr hg) ((n-1)*(n+1))
    rw [mul_one,← hu] at hsn
    have hgu : J.Good u := by
      refine ⟨hsmall.trans hp.le,?_⟩
      rw [sub_zero]
      apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (by norm_num : (2:K) ≠ 0))
      rw [one_mul]
      exact (squareControl hsn).trans hsmall
    have h3 : ‖(3:K)‖ = 1 := by simpa using coprime_unit (by decide : Nat.Coprime 3 2) hp'
    have h6 : ‖(6:K)‖ = ‖(2:K)‖ := by rw [show (6:K)=2*3 by norm_num,norm_mul,h3,mul_one]
    rw [← h6]
    apply sixthLoss hz
    rw [huy,sub_eq_add_neg]
    exact hgi.mul (hn.add hgu.neg)

end Erdos137.Relative
#print axioms Erdos137.Relative.atTwo
