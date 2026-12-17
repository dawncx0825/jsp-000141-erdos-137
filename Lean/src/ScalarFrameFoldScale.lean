import ScalarFrameProject

/- Folded bands may live many periods apart. Shrink all heights by
one common factor. On this chord point every branch generator acts
as p on its own strip, so the full tile has one common order bound. -/
namespace Erdos137.Scalar.Frame.Cold
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {b : Budget p} {P : Prism p K}

def ratio (b : Budget p) := min 1 (threshold p b.shifts / b.energy)

theorem ratio_pos (b : Budget p) : 0 < ratio b :=
  lt_min one_pos (div_pos (threshold_pos _ _) b.pos)

theorem ratio_unit (b : Budget p) : ratio b ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(ratio_pos b).le,min_le_left ..⟩

def shrink (g : Strip b) : Strip b :=
  g.lower (fun r => ratio b * g r) (measurable_const.mul g.measurable)
    (fun r _ => ⟨mul_nonneg (ratio_pos b).le (g.nonneg _),
      mul_le_of_le_one_left (g.nonneg r) (ratio_unit b).2⟩)
    (fun _ hr => by rw [g.off hr,mul_zero])

theorem shrink_le (g : Strip b) : shrink g ≤ g :=
  fun r => mul_le_of_le_one_left (g.nonneg r) (ratio_unit b).2

theorem shrink_chord (g : Strip b) : Strip.Chord (ratio b) ⊥ g (shrink g) :=
  ⟨ratio_unit b,fun _ _ => by rw [Strip.bot_apply,mul_zero,zero_add]; rfl⟩

theorem shrink_area (g : Strip b) : (shrink g).area = ratio b * g.area := by
  rw [(shrink_chord g).area,Strip.area_bot,mul_zero,zero_add]

theorem shrink_low {m : ℕ} (hm : m ≤ b.shifts) (g : Strip b) :
    (shrink g).Low (threshold p m) := by
  intro r hr
  change r * (ratio b * g r) ≤ _
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (g.low hr) (ratio_pos b).le).trans ?_
  refine ((le_div_iff₀ b.pos).mp (min_le_right (1:ℝ) (threshold p b.shifts / b.energy))).trans ?_
  exact div_le_div_of_nonneg_left (Real.log_nonneg (prime_gt p).le)
    (pow_pos (zero_lt_one.trans (prime_gt p)) _) (pow_le_pow_right₀ (prime_gt p).le hm)

variable (T : Jets.Frame L P b) (I : Sector) {m : ℕ}

theorem small_block (hm : m ≤ b.shifts) (j : ℕ) (g : Strip b) :
    T.block I m j (shrink g) = T.block I 0 j (shrink g) := by
  have h (n : ℕ) (hn : n ≤ b.shifts) :
      T.C.star ((p.val:P.R)^(b.n-j)) (T.F I (shrink g)) = T.block I n j (shrink g) :=
    T.C.star_congr (T.C.kill_dvd (T.kill_p_sub_xi I (shrink_low hn g)) (sub_dvd_pow_sub_pow ..))
  exact (h _ hm).symm.trans (h _ (Nat.zero_le _))

end
end Erdos137.Scalar.Frame.Cold
