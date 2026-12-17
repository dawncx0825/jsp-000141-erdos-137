import GeomSweepJoint

/- Route the shared multiplier through the actual coordinates of
   the same trial, with its genuine score at the cold place. -/
noncomputable section
namespace Erdos137.Relative
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice WindowPrice.Mux Finset Hermite NumberField MvPolynomial Filter Real
open scoped Classical BigOperators Topology

theorem High.no_constant {α K : Type} [Fintype α] [CommRing K] {w : α → ℝ}
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ i, M ≤ w i) {Q : MvPolynomial α K}
    (hQ : Q.constantCoeff = 0) : High w M Q := by
  intro d hd
  have hn : d ≠ 0 := by
    rintro rfl
    exact mem_support_iff.mp hd (by rw [← constantCoeff_eq]; exact hQ)
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr hn
  rw [High.formula]
  refine le_trans ((h i).trans ?_) (single_le_sum (f := fun j => (d j:ℝ) * w j)
    (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hM.trans (h j))) (mem_univ i))
  exact le_mul_of_one_le_left (hM.trans (h i))
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))

namespace Multiplex.Gather
open Clock
variable {E X D : Type} [Field E] [NumberField E] {A : Env X}
  (G : Joint.Plan E A) [Fintype D] [DecidableEq D] (P : Mux E A Unit D 1)
  (g : Factor) {κ M T u : ℝ} (hk : 0 < κ) [Fintype X] (v : InfinitePlace E)
  (n : ℕ) (C : ℝ) (b : ℕ)

def allPorts (i : Channels G D n) := port G P g i.1 n b i.2

def jointPoly (Q : MvPolynomial (Channels G D n) (𝓞 E)) :=
  rename (allPorts G P g n b) (MvPolynomial.map
    ((algebraMap E (AlgebraicClosure E)).comp (algebraMap (𝓞 E) E)) Q)

theorem joint_high (hM : 0 ≤ M)
    (hc : ∀ m, Ordered G P g m C (rad G P g hk C v n) κ M T)
    {Q : MvPolynomial (Channels G D n) (𝓞 E)} (hQ : Q.constantCoeff = 0) :
    High (load G P g hk C v n T u b) (M/b) (jointPoly G P g n b Q) := by
  let w := fun i : Channels G D n => wt G P g i.1 C (rad G P g hk C v n) κ T i.2
  have hw (i : Channels G D n) : M ≤ w i := by
    let q := beginAt (pin G D i.1) i.2.1 + i.2.2.val
    let p : Live (pin G D i.1) n q := ⟨i.2,rfl⟩
    exact (Node.allow M hM).trans ((hc i.1 q).large p)
  exact ((High.no_constant hM hw hQ).preserve (support_map_subset _ _)).scale
    (allPorts G P g n b) (Nat.cast_nonneg b) (fun _ => rfl)

def angles (z : (routing G P g n).Vars b → ℂ)
    (hz : OnTorus G P g C z κ M (rad G P g hk C v n)) : Domain G P g hk v n :=
  fun m => ⟨fun a => point G P g m z (some a),fun a => (panel_norm G P g m hk v z hz a).le⟩

theorem angle_norm (z : (routing G P g n).Vars b → ℂ)
    (hz : OnTorus G P g C z κ M (rad G P g hk C v n)) (m : Mark G) (i : Act G m D n) :
    ‖(angles G P g hk v n C b z hz m).val i‖ = panel G P g m hk v n i :=
  panel_norm G P g m hk v z hz i

variable [Nonempty X]
theorem actual_scalar [IsTotallyComplex E] {r : E} (hr : r^2 = 3) {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℝ, ∀ᶠ M : ℝ in atTop, ∀ (T u : ℝ),
      (∀ m, Ordered G P g m C (rad G P g hk C v n) κ M T) →
      ∀ b : ℕ, ∃ Q : MvPolynomial ((routing G P g n).ports b) (AlgebraicClosure E),
        High (load G P g hk C v n T u b) (M/b) Q ∧
        ∀ (τ : AlgebraicClosure E →+* ℂ), τ.comp (algebraMap E (AlgebraicClosure E)) = v.embedding →
        ∀ z : (routing G P g n).Vars b → ℂ, ∀ hz : OnTorus G P g C z κ M (rad G P g hk C v n),
          let a := angles G P g hk v n C b z hz
          let L := (compensation G P g hk v n τ b a).re + ε
          0 ≤ L+B ∧ ‖eval₂Hom τ z (1 + warp Q)‖ ≤ Real.exp L := by
  obtain ⟨B,η,hη,h⟩ := joint_scalar G P g hk v n hr he
  refine ⟨B,?_⟩
  have ht : Tendsto (fun M : ℝ => -M/κ) atTop atBot := by
    simp only [neg_div]
    exact tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const hk)
  filter_upwards [eventually_ge_atTop 0,(tendsto_exp_atBot.comp ht).eventually
    (gt_mem_nhds hη)] with M hM hd
  intro T u hc b
  obtain ⟨Q,hQ,hq⟩ := h b
  refine ⟨jointPoly G P g n b Q,joint_high G P g hk v n C b hM hc hQ,?_⟩
  intro τ hτ z hz a L
  have hw : ‖z none‖ ≤ η := (hz none).trans_le (le_of_lt hd)
  refine ⟨(hq τ hτ a _ hw).1,?_⟩
  rw [map_add,map_one,warp,map_mul,map_sub,map_one,eval₂Hom_X',eval₂Hom_rename,
    jointPoly,eval₂Hom_rename,eval₂Hom_map_hom,← RingHom.comp_assoc,hτ]
  exact (hq τ hτ a _ hw).2

end Multiplex.Gather
end Erdos137.Relative
#print axioms Erdos137.Relative.Multiplex.Gather.actual_scalar
