import JSP300.Jet

namespace Erdos364.Jet

variable {K L : Type*} [NormedField K] [NormedField L]
  (J : Jet K L) {c : L} {r : K}

/-- Multiplication by an integral factor preserves the two jet error bounds. -/
def relative (c : L) (hc : ‖c‖ ≤ 1) : Jet K L where
  f := J.f
  iso := J.iso
  D := fun x => c * J.D x
  add x y := by
    rw [← mul_sub,← mul_sub,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (J.add x y)
  mul x y := by
    rw [mul_left_comm (J.f x) c, mul_left_comm (J.f y) c, ← mul_sub,← mul_sub,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (J.mul x y)

@[simp] theorem relative_D (hc : ‖c‖ ≤ 1) (x : K) :
    (J.relative c hc).D x = c * J.D x := rfl

@[simp] theorem relative_f (hc : ‖c‖ ≤ 1) : (J.relative c hc).f = J.f := rfl

theorem relative_error (hc : ‖c‖ ≤ 1) (x : K) (t : L) :
    ‖(J.relative c hc).D x - c * t‖ = ‖J.D x - t‖ * ‖c‖ := by
  rw [relative_D,← mul_sub,norm_mul,mul_comm]

theorem relative_norm (hc : ‖c‖ ≤ 1) (x : K) :
    ‖(J.relative c hc).D x‖ = ‖J.D x‖ * ‖c‖ := by
  rw [relative_D,norm_mul,mul_comm]

theorem relative_tracks (hc : ‖c‖ ≤ 1) (x : K) (t : L) :
    (J.relative c hc).Tracks x (c*t) ↔ ‖x‖ ≤ 1 ∧ ‖J.D x - t‖ * ‖c‖ ≤ 1 := by
  rw [Tracks,relative_error]

theorem relative_good (hc : ‖c‖ ≤ 1) (x : K) :
    (J.relative c hc).Good x ↔ ‖x‖ ≤ 1 ∧ ‖J.D x‖ * ‖c‖ ≤ 1 := by
  rw [Good,Tracks,sub_zero,relative_norm]

variable [IsUltrametricDist K] [IsUltrametricDist L]

omit [IsUltrametricDist L] in
theorem root_integral (hr : r^2 = 3) : ‖r‖ ≤ 1 := by
  have h : ‖(3:K)‖ ≤ 1 := by
    simpa using (IsUltrametricDist.norm_natCast_le_one (R:=K) 3)
  rw [← hr,norm_pow] at h
  exact le_of_sq_le_sq (by rwa [one_pow]) zero_le_one

omit [IsUltrametricDist L] in
theorem different_integral (hr : r^2 = 3) : ‖2*r‖ ≤ 1 := by
  refine mul_bound ?_ (root_integral hr)
  simpa using (IsUltrametricDist.norm_natCast_le_one (R:=K) 2)

/-- Differentiating r² = 3 bounds the absolute derivative with the different
as multiplier, including at primes above 2 and 3. -/
theorem root_derivative (hr : r^2 = 3) : ‖J.D r‖ * ‖2*r‖ ≤ 1 := by
  have h3 : J.Good 3 := by
    simpa using (show J.Good ((3:ℕ):K) from natCast_mem J.integral 3)
  have hr' : J.Tracks r (J.D r) := ⟨root_integral hr, by simp⟩
  have hrr : J.Good (r*r) := by rwa [← sq,hr]
  have h := (hr'.mul hr').solve hrr
  rw [← two_mul,← mul_assoc,← map_ofNat J.f 2,← map_mul,norm_mul,J.iso,mul_comm] at h
  exact h

theorem relative_good_root (hr : r^2 = 3) (hc : ‖c‖ ≤ ‖2*r‖) :
    (J.relative c (hc.trans (different_integral hr))).Good r := by
  rw [relative_good]
  exact ⟨root_integral hr,
    (mul_le_mul_of_nonneg_left hc (norm_nonneg _)).trans (J.root_derivative hr)⟩

end Erdos364.Jet
