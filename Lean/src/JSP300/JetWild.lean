import JSP300.JetScalar

namespace Erdos364.Jet

open IsUltrametricDist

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

omit [IsUltrametricDist K] in
private lemma three_cap (hr : r^2 = 3) (hg : J.Good r) : Precision J 3 0 ‖r‖ := by
  have h := Precision.self J r
  have hh := (h.mul h).mono (mul_le_of_le_one_right (norm_nonneg _) hg.1)
  rw [← sq,hr] at hh
  have hd := hg.2
  rw [sub_zero] at hd
  have h1 : ‖J.f r * J.D r‖ ≤ ‖r‖ := by
    rw [norm_mul,J.iso]
    exact mul_le_of_le_one_right (norm_nonneg _) hd
  refine ⟨hh.1,?_⟩
  rw [sub_zero]
  simpa only [sub_add_cancel] using add_cap hh.2 (add_cap h1 h1)

/- The small quantity is w=z⁸−1. Comparing the other two terms with
the known value gives the missing cube bound. -/
omit [IsUltrametricDist L] in
private lemma small_cube (hx : ‖x‖ ≤ 1)
    (h : ‖(x+1)^3-1‖ ≤ ‖(3:K)‖) : ‖x‖^3 ≤ ‖(3:K)‖ := by
  have he : ‖-(3*(x*x+x))‖ ≤ ‖(3:K)‖ := by
    rw [norm_neg,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (plus (mul_bound hx hx) hx)
  rw [← norm_pow,show x^3=(x+1)^3-1 + -(3*(x*x+x)) by ring]
  exact add_cap h he

private lemma binomial_cap (hr : r^2 = 3) (hg : J.Good r) (hx : ‖x‖ ≤ 1)
    (hv : ‖(x+1)^3-1‖ ≤ ‖(3:K)‖) :
    Precision J ((x+1)^3-1) (J.f 3*(J.f x+1)^2*J.D x) ‖r‖ := by
  have ht := three_cap hr hg
  have h := Precision.self J x
  have hh := h.mono hx
  have h2 := hh.mul hh
  rw [one_mul] at h2
  have h3 := ht.mul (h2.add hh)
  rw [mul_one] at h3
  have h4 := (h.mul h).mul h
  rw [← sq,← pow_succ,← sq,← pow_succ] at h4
  have h5 := h4.mono ((small_cube hx hv).trans ht.1)
  have he : J.f 3=(3:L) := by rw [show (3:K)=1+1+1 by ring,map_add,map_add,map_one]; ring
  convert h5.add h3 using 1
  · ring
  · rw [map_pow,map_add,map_mul,he]
    ring

private lemma eighth (J : Jet K L) (hz : ‖z‖ = 1) :
    J.Tracks (z^8-1) (J.f 8*J.f z^7*J.D z) := by
  have h : J.Tracks z (J.D z) := ⟨hz.le,by simp⟩
  have h2 := h.mul h
  have h4 := h2.mul h2
  have h8 := h4.mul h4
  have he : J.f 8=(8:L) := by
    simpa using (map_natCast J.f 8)
  convert h8.add (Tracks.neg J.good_one) using 1
  · ring
  · simp only [map_mul,he]
    ring

theorem wild (hr : r^2 = 3) (hg : J.Good r) (hp : ‖(3:K)‖ < 1) (hz : ‖z‖ = 1)
    (hv : ‖z^24-1‖ ≤ ‖(3:K)‖) (hd : ‖J.D (z^24-1)‖ ≤ ‖r‖) :
    ‖J.D z‖*‖r‖ ≤ 1 := by
  by_cases h0 : r = 0
  · simp [h0]
  let w := z^8-1
  have h8 := eighth J hz
  have he : (w+1)^3-1 = z^24-1 := by unfold w; rw [sub_add_cancel,← pow_mul]
  have hnear : ‖(w+1)^3-1‖ ≤ ‖(3:K)‖ := he.symm ▸ hv
  have h := binomial_cap hr hg h8.1 hnear
  change Precision J ((w+1)^3-1) (J.f 3*(J.f w+1)^2*J.D w) ‖r‖ at h
  rw [he] at h
  have hh := h.recover hd
  have h1 : ‖J.f w + 1‖ = 1 := by rw [← map_one J.f,← map_add,J.iso]; unfold w; rw [sub_add_cancel,norm_pow,hz,one_pow]
  rw [norm_mul,norm_mul,norm_pow,h1,one_pow,mul_one,J.iso,← hr,norm_pow,sq,mul_assoc] at hh
  have h2 := le_of_mul_le_mul_left (show ‖r‖*(‖r‖*‖J.D w‖) ≤ ‖r‖*1 by rwa [mul_one])
    (norm_pos_iff.mpr h0)
  let P := J.f 8*J.f z^7*J.D z
  have h3 : ‖J.D w-P‖*‖r‖ ≤ 1 :=
    (mul_le_of_le_one_right (norm_nonneg _) hg.1).trans h8.2
  have h4 : ‖P‖ ≤ max ‖J.D w‖ ‖J.D w-P‖ := by
    simpa only [norm_neg,show J.D w + -(J.D w-P) = P by ring] using
      norm_add_le_max (J.D w) (-(J.D w-P))
  have h5 := mul_le_mul_of_nonneg_right h4 (norm_nonneg r)
  rw [max_mul_of_nonneg _ _ (norm_nonneg _)] at h5
  have h6 := h5.trans (max_le (by rwa [mul_comm]) h3)
  have hu : ‖(8:K)‖ = 1 := by
    simpa using Directions.coprime_unit (show Nat.Coprime 8 3 by decide)
      (by simpa using hp : ‖((3:ℕ):K)‖ < 1)
  unfold P at h6
  rwa [norm_mul,norm_mul,J.iso,hu,norm_pow,J.iso,hz,one_pow,one_mul,one_mul] at h6

end Erdos364.Jet
