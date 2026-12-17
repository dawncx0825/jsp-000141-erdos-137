import UpFinalSheetPartFiber

set_option autoImplicit false

namespace Erdos137.FinalSheetAssembly

open NumberField Module Filter Finset Real
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone Jets Profile
open Erdos137.Up Erdos137.Up.Calendar Erdos137.PrimeSplit Erdos137.PrimeSplit.Placement
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow
open Erdos137.Scalar.Frame.Cold.Prior Erdos137.Scalar.Frame.Cold.Prior.Carry
open Erdos137.Scalar.Frame.Cold.Prior.Output
open Erdos137.Calibration Erdos137.Calibration.Edge Erdos137.Calibration.Edge.Joint
open Erdos137.FinalOpen Erdos137.FinalPlanSetup Erdos137.FinalPlan
open Erdos137.FinalStage Erdos137.FinalClose Erdos137.FinalSheetHelpers
open Erdos137.Price Erdos137.Price.D5 Erdos137.Relative

open scoped Classical BigOperators Topology

noncomputable section

attribute [local instance] Reading.finite Reading.nonempty Erdos137.Relative.Joint.allProfiles
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh

set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

/-- `RowOldFiberTag` embeds into `Gal(E/ℚ) × ↥A.m.s ⊕ Fin (fillerCount A B.a_yg)`. -/
def rowOldFiberEmbed
    {E J_sym : Type} [Field E] [NumberField E] [Fintype J_sym] [IsGalois ℚ E]
    {X Z M n_coord G m₁ n_kit D_alloc : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M}
    {t_mesh : ℝ} {V U : J_sym → Actual E} {fee : J_sym → ℝ}
    {D_leaf : ∀ i, LeafData hζ t_mesh X Z (V i) (fee i)}
    {A : Arrangement hζ V U fee D_leaf} {C_alloc C₀ : ℝ} {T_supp : Finset (FinPlace E)}
    (B : GridAllocBase A n_coord G m₁ n_kit C_alloc C₀ D_alloc T_supp)
    (s : Fin (Fintype.card J_sym + 1)) (inc : Bool) (y : Parts X Z) :
    RowOldFiberTag B s inc y → (Gal(E/ℚ) × ↥A.m.s) ⊕ Fin (fillerCount A B.a_yg)
  | ⟨g, .inl ⟨⟨j, _⟩, (i_f, d_f)⟩⟩ => .inr (runFillerIdx A B.a_yg j y g i_f d_f)
  | ⟨g, .inr (.inl u_act)⟩ =>
      match inc, u_act with
      | false, u_e => u_e.elim
      | true, u_m => .inl (g, u_m.1)
  | ⟨g, .inr (.inr (.inl c))⟩ => .inr (commonFillerIdx A B.a_yg y g c)
  | ⟨g, .inr (.inr (.inr r_run))⟩ =>
      .inr (runFillerIdx A B.a_yg (PrimeSplit.earlier s r_run.1) y g r_run.2.1 r_run.2.2)

theorem rowOldFiberEmbed_injective
    {E J_sym : Type} [Field E] [NumberField E] [Fintype J_sym] [IsGalois ℚ E]
    {X Z M n_coord G m₁ n_kit D_alloc : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M}
    {t_mesh : ℝ} {V U : J_sym → Actual E} {fee : J_sym → ℝ}
    {D_leaf : ∀ i, LeafData hζ t_mesh X Z (V i) (fee i)}
    {A : Arrangement hζ V U fee D_leaf} {C_alloc C₀ : ℝ} {T_supp : Finset (FinPlace E)}
    (B : GridAllocBase A n_coord G m₁ n_kit C_alloc C₀ D_alloc T_supp)
    (s : Fin (Fintype.card J_sym + 1)) (inc : Bool) (y : Parts X Z) :
    Function.Injective (rowOldFiberEmbed B s inc y) := by
  have hrun_sig : ∀ (j : Fin (Fintype.card J_sym)) (g : Gal(E/ℚ))
      (i_f : Fin ((B.a_yg y g).n j)) (d_f : Fin (Module.finrank ℚ E)),
      (eFiller A B.a_yg).symm (runFillerIdx A B.a_yg j y g i_f d_f) =
        ⟨j.succ, y, g, (i_f, d_f)⟩ := fun _ _ _ _ => Equiv.symm_apply_apply _ _
  have hcom_sig : ∀ (g : Gal(E/ℚ)) (c : ↥(Pattern.common (symPatterns A y g)).points),
      (eFiller A B.a_yg).symm (commonFillerIdx A B.a_yg y g c) =
        ⟨0, y, g, c⟩ := fun _ _ => Equiv.symm_apply_apply _ _
  intro t₁ t₂ heq
  rcases t₁ with ⟨g₁, ⟨⟨j₁, hj₁⟩, ⟨i₁, d₁⟩⟩ | (u₁ | (c₁ | r₁))⟩ <;>
    rcases t₂ with ⟨g₂, ⟨⟨j₂, hj₂⟩, ⟨i₂, d₂⟩⟩ | (u₂ | (c₂ | r₂))⟩
  · have hs := congrArg (eFiller A B.a_yg).symm ( Sum.inr.inj heq )
    rw [hrun_sig, hrun_sig] at hs
    have hj : j₁ = j₂ := Fin.succ_injective _ (Sigma.mk.inj hs).1
    subst hj
    have hrest1 := eq_of_heq (Sigma.mk.inj hs).2
    have hrest2 := eq_of_heq (Sigma.mk.inj hrest1).2
    have hg : g₁ = g₂ := (Sigma.mk.inj hrest2).1
    subst hg
    have hp := eq_of_heq (Sigma.mk.inj hrest2).2
    rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    rfl
  · cases inc; exact u₂.elim; simp [rowOldFiberEmbed] at heq
  · have hs := congrArg (fun z => ((eFiller A B.a_yg).symm z).1) (Sum.inr.inj heq)
    rw [hrun_sig, hcom_sig] at hs
    exact False.elim (Fin.succ_ne_zero j₁ hs)
  · have hs := congrArg (fun z => ((eFiller A B.a_yg).symm z).1) (Sum.inr.inj heq)
    rw [hrun_sig, hrun_sig] at hs
    have hj : j₁ = PrimeSplit.earlier s r₂.1 := Fin.succ_injective _ hs
    have hlt : (PrimeSplit.earlier s r₂.1).val < s.val := r₂.1.isLt
    omega
  · cases inc; exact u₁.elim; simp [rowOldFiberEmbed] at heq
  · cases inc
    · exact u₁.elim
    · have hp := Prod.mk.inj (Sum.inl.inj heq)
      rcases hp with ⟨rfl, hu⟩
      have huv : u₁.1 = u₂.1 := hu
      have hu_eq : u₁ = u₂ := Subtype.ext huv
      rw [hu_eq]
  · cases inc; exact u₁.elim; simp [rowOldFiberEmbed] at heq
  · cases inc; exact u₁.elim; simp [rowOldFiberEmbed] at heq
  · have hs := congrArg (fun z => ((eFiller A B.a_yg).symm z).1) (Sum.inr.inj heq)
    rw [hcom_sig, hrun_sig] at hs
    exact False.elim (Fin.succ_ne_zero j₂ hs.symm)
  · cases inc; exact u₂.elim; simp [rowOldFiberEmbed] at heq
  · have hs := congrArg (eFiller A B.a_yg).symm (Sum.inr.inj heq)
    rw [hcom_sig, hcom_sig] at hs
    have hrest1 := eq_of_heq (Sigma.mk.inj hs).2
    have hrest2 := eq_of_heq (Sigma.mk.inj hrest1).2
    have hg : g₁ = g₂ := (Sigma.mk.inj hrest2).1
    subst hg
    have hc : c₁ = c₂ := eq_of_heq (Sigma.mk.inj hrest2).2
    subst hc
    rfl
  · have hs := congrArg (fun z => ((eFiller A B.a_yg).symm z).1) (Sum.inr.inj heq)
    rw [hcom_sig, hrun_sig] at hs
    exact False.elim (Fin.succ_ne_zero (PrimeSplit.earlier s r₂.1) hs.symm)
  · have hs := congrArg (fun z => ((eFiller A B.a_yg).symm z).1) (Sum.inr.inj heq)
    rw [hrun_sig, hrun_sig] at hs
    have hj : PrimeSplit.earlier s r₁.1 = j₂ := Fin.succ_injective _ hs
    have hlt : (PrimeSplit.earlier s r₁.1).val < s.val := r₁.1.isLt
    omega
  · cases inc; exact u₂.elim; simp [rowOldFiberEmbed] at heq
  · have hs := congrArg (fun z => ((eFiller A B.a_yg).symm z).1) (Sum.inr.inj heq)
    rw [hrun_sig, hcom_sig] at hs
    exact False.elim (Fin.succ_ne_zero (PrimeSplit.earlier s r₁.1) hs)
  · have hs := congrArg (eFiller A B.a_yg).symm (Sum.inr.inj heq)
    rw [hrun_sig, hrun_sig] at hs
    have hj : PrimeSplit.earlier s r₁.1 = PrimeSplit.earlier s r₂.1 :=
      Fin.succ_injective _ (Sigma.mk.inj hs).1
    have hv := congrArg Fin.val hj
    have hq : r₁.1 = r₂.1 := Fin.ext hv
    rcases r₁ with ⟨q₁, i₁, d₁⟩
    rcases r₂ with ⟨q₂, i₂, d₂⟩
    dsimp only at hq
    subst hq
    have hrest1 := eq_of_heq (Sigma.mk.inj hs).2
    have hrest2 := eq_of_heq (Sigma.mk.inj hrest1).2
    have hg : g₁ = g₂ := (Sigma.mk.inj hrest2).1
    subst hg
    have hp := eq_of_heq (Sigma.mk.inj hrest2).2
    rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    rfl

theorem oldFiberTag_card_le
    {E J_sym : Type} [Field E] [NumberField E] [Fintype J_sym] [IsGalois ℚ E]
    {X Z M n_coord G m₁ n_kit D_alloc : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M}
    {t_mesh : ℝ} {V U : J_sym → Actual E} {fee : J_sym → ℝ}
    {D_leaf : ∀ i, LeafData hζ t_mesh X Z (V i) (fee i)}
    {A : Arrangement hζ V U fee D_leaf} {C_alloc C₀ : ℝ} {T_supp : Finset (FinPlace E)}
    (B : GridAllocBase A n_coord G m₁ n_kit C_alloc C₀ D_alloc T_supp)
    (p_sel : Fin G) (u₀ : Fin (r₄Card J_sym n_coord))
    (w : OtherWords (m := fun _ : Fin G => r₄Card J_sym n_coord) p_sel u₀)
    (i_sym : J_sym) (y : Parts X Z) :
    Fintype.card (OldFiberTag B p_sel u₀ w i_sym y) ≤
      (G + 1) * (Fintype.card (Gal(E/ℚ)) * Fintype.card A.m.s + fillerCount A B.a_yg) := by
  have hrow : ∀ (s : Fin (Fintype.card J_sym + 1)) (inc : Bool),
      Fintype.card (RowOldFiberTag B s inc y) ≤
        Fintype.card (Gal(E/ℚ)) * Fintype.card A.m.s + fillerCount A B.a_yg := by
    intro s inc
    refine (Fintype.card_le_of_injective _ (rowOldFiberEmbed_injective B s inc y)).trans_eq ?_
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  unfold OldFiberTag
  rw [Fintype.card_sum, Fintype.card_sigma]
  have hsub : Fintype.card {r : Fin G // r < p_sel} ≤ G :=
    (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans_eq (Fintype.card_fin G)
  let M_r := Fintype.card (Gal(E/ℚ)) * Fintype.card A.m.s + fillerCount A B.a_yg
  calc Fintype.card (RowOldFiberTag B ((Fintype.equivFin J_sym i_sym).succ) false y) +
        ∑ r : {r : Fin G // r < p_sel},
          Fintype.card (RowOldFiberTag B (symOf B.e_rk (w.1 r.1)) true y)
      ≤ M_r + ∑ _r : {r : Fin G // r < p_sel}, M_r :=
        Nat.add_le_add (hrow _ _) (Finset.sum_le_sum fun r _ => hrow _ _)
    _ = M_r + Fintype.card {r : Fin G // r < p_sel} * M_r := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ ≤ M_r + G * M_r := Nat.add_le_add_left (Nat.mul_le_mul_right M_r hsub) M_r
    _ = (G + 1) * M_r := by ring

end
end Erdos137.FinalSheetAssembly

#print axioms Erdos137.FinalSheetAssembly.rowOldFiberEmbed_injective
#print axioms Erdos137.FinalSheetAssembly.oldFiberTag_card_le
