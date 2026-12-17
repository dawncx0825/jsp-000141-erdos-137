import UpTensorLetterLevel
import UpChebEdgeOffset
namespace Erdos137.Calibration.Edge
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone NumberField Finset Jets Profile
open scoped Classical BigOperators
noncomputable section

/-- Reflect the evaluation depth through the midpoint after bounding the
chord by its endpoint values. No derivative estimates are needed. -/
theorem reflected_bound {f : ℝ → ℝ} {T a b : ℝ}
    (hT : 0 < T) (hb : 0 ≤ b) (hf : ConvexOn ℝ (Set.Icc 0 T) f)
    (hl : f 0 ≤ a) (hr : f T ≤ a) (hm : -b ≤ f (T/2))
    {x : ℝ} (hx : x ∈ Set.Icc 0 T) : |f x| ≤ a + 2*b := by
  have hi : ∀ z ∈ Set.Icc 0 T, f z ≤ a := by
    intro z hz
    have h : 0 ≤ z/T := div_nonneg hz.1 hT.le
    have h' : 0 ≤ 1-z/T := sub_nonneg.mpr ((div_le_one hT).mpr hz.2)
    have hh := hf.2 (show 0 ∈ Set.Icc (0:ℝ) T from ⟨le_rfl,hT.le⟩)
      (show T ∈ Set.Icc (0:ℝ) T from ⟨hT.le,le_rfl⟩) h' h (by ring)
    simp only [smul_eq_mul,mul_zero,zero_add,div_mul_cancel₀ _ hT.ne'] at hh
    exact hh.trans ((add_le_add (mul_le_mul_of_nonneg_left hl h')
      (mul_le_mul_of_nonneg_left hr h)).trans_eq (by ring))
  have hy : T-x ∈ Set.Icc (0:ℝ) T := ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩
  have h := hf.2 hx hy (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul,show (1:ℝ)/2*x+1/2*(T-x)=T/2 by ring] at h
  exact abs_le.mpr ⟨by linarith only [hm,h,hi _ hy],by linarith only [hi _ hx,hb]⟩

variable {K Λ α β σ : Type} [Field K] [NumberField K] [IsGalois ℚ K] [Profiles]
    {G n b : ℕ} [NeZero n] [NeZero b] (W : WindowPrice.System K)
    (A : Packets K Λ G n b) (l : Λ) (rate : ℝ)

def Packets.error (t : ℝ) :=
  W.C.cost (plain (m:=fun _ : Fin G => n) A.c A.Φ A.typed (A.T l) t) /
    (b * (Fintype.card (Fin G → Fin n):ℝ) * A.ω) - A.base l - t * rate

omit [IsGalois ℚ K] [NeZero b] in
theorem Packets.error_convex (top : ℝ) (hw : 0 < A.ω) :
    ConvexOn ℝ (Set.Icc 0 top) (Packets.error W A l rate) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x _ y _ a b' ha hb h
  have hmix : Test.Mix a b'
      (plain (m:=fun _ : Fin G => n) A.c A.Φ A.typed (A.T l) x)
      (plain (m:=fun _ : Fin G => n) A.c A.Φ A.typed (A.T l) y)
      (plain (m:=fun _ : Fin G => n) A.c A.Φ A.typed (A.T l) (a*x+b'*y)) := by
    unfold plain batch
    refine Test.Mix.add ?_ (Test.Mix.sum fun _ _ => Test.Mix.sum fun _ _ => .run le_rfl)
    convert Test.Mix.refl (A.T l) b' using 1
    linarith
  have hu := div_le_div_of_nonneg_right (W.C_mix ha hb hmix)
    (by positivity : 0 ≤ b * (Fintype.card (Fin G → Fin n):ℝ) * A.ω)
  rw [add_div,mul_div_assoc,mul_div_assoc] at hu
  simp only [smul_eq_mul,Packets.error]
  linarith only [hu,congrArg (fun z => z * A.base l) h]

omit [NeZero b] in
theorem Packets.error_eq (t : ℝ) :
    Packets.error W A l rate t =
      measured (m:=fun _ : Fin G => n) (fun _ => 1) A.c A.Φ A.typed (A.T l) W A.ω
        (A.base l) (fun _ => t) - t * rate := by
  unfold Packets.error measured
  rw [uniform_cost (m:=fun _ : Fin G => n) (fun _ => 1) A.c A.Φ A.typed (A.T l) W
    (fun _ => isUnit_one)]

variable {H D ρ : ℝ}
set_option maxHeartbeats 1400000 in
theorem error_step {p : Fin G} {A B : Packets K Λ G n b} (u : GrowthStep p A B D H ρ)
    {t : ℝ} (ht : t ≤ D+G*H) :
    Packets.error W A l rate t - ρ ≤ Packets.error W B l rate t := by
  rw [Packets.error_eq,Packets.error_eq,sub_right_comm]
  refine sub_le_sub ?_ le_rfl
  rw [grouped_pay _ _ _ _ _ _ _ _ _ _ _ _ u.old, grouped_pay _ _ _ _ _ _ _ _ _ _ _ _ u.new]
  refine pagePay_level (m:=fun _ : Fin G => n) p u.t (fun _ => 1) u.c u.hc (u.r l)
    (fun i => (u.g i).start) W rfl (fun i => (u.g i).finish) _ _ _ _ ?_ ?_
  · have hcard : 0 < Fintype.card (Others p u.t) := Fintype.card_pos
    exact mul_pos (mul_pos (Nat.cast_pos.mpr (NeZero.pos b)) (Nat.cast_pos.mpr hcard)) u.pos
  intro i
  exact (u.g i).with_rows W (u.r l i)
    (rowQuery (m:=fun _ : Fin G => n) p u.t (fun _ => 1) u.c u.hc (fun _ => t) i)
    (u.allowed l i) (u.high l i) (fun _ => rfl) (fun _ => ht.trans u.top) (u.cost i)

end
end Erdos137.Calibration.Edge
#print axioms Erdos137.Calibration.Edge.reflected_bound
#print axioms Erdos137.Calibration.Edge.error_step
