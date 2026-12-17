import UpFinalSheetPartRun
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
namespace MarkSum
variable {R : Type} [AddCommMonoid R]
variable
    {E J_sym : Type} [Field E] [NumberField E] [Fintype J_sym] [IsGalois ℚ E]
    {X Z M n_coord G m₁ n_kit D_alloc : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M}
    {t_mesh : ℝ} {V U : J_sym → Actual E} {fee : J_sym → ℝ}
    {D_leaf : ∀ i, LeafData hζ t_mesh X Z (V i) (fee i)}
    {A : Arrangement hζ V U fee D_leaf} {C_alloc C₀ : ℝ} {T_supp : Finset (FinPlace E)}
    (B : GridAllocBase A n_coord G m₁ n_kit C_alloc C₀ D_alloc T_supp)
    (s : Fin (Fintype.card J_sym + 1))
variable (P : GridPassEnv B)
    (f : Parts X Z × Fin n_kit → Gal(E/ℚ) → Band → R)
    (r : Fin G) (z : Fin m₁)
    {i₀ : Fin (G * (m₁ + fillerCount A B.a_yg))}
    (h_fill : ∀ idx : Fin (fillerCount A B.a_yg),
      i₀ < filler G m₁ (fillerCount A B.a_yg) (r, idx))
    (inc : Bool)
    (h_cand : inc = true → i₀ < candidate G m₁ (fillerCount A B.a_yg) (r, z))

variable [Nonempty (Parts X Z)] (y : Parts X Z) (u : Fin n_kit) (g : Gal(E/ℚ))

def activeValue (i : ↥(A.m.s)) : R :=
  f (y,u) g (padded G ((A.m.band i).scale (portion y *
    Real.exp (P.x_pos (candidate G m₁ (fillerCount A B.a_yg) (r, z))))
    (mul_pos (portion_pos _) (Real.exp_pos _))))

theorem active (b : ↥(symActive A y g s)) :
    localValue B s P f r z y u g (.inl b) = activeValue B P f r z y u g b.1 := by
  unfold localValue activeValue
  erw [placed_active (symPatterns A y g) (B.a_yg y g) B.hr_ord (mesh_start A.m _ B.hT) s _ _ _ b (A.m.band b.1) rfl rfl]
  apply congrArg (f (y,u) g)
  apply congrArg (padded G)
  ext <;> simp only [Band.lo_scale,Band.hi_scale,Real.exp_log (portion_pos _)]

theorem lower (b : ↥(Pattern.common (symPatterns A y g)).points ⊕
        RunIndex (B.a_yg y g).n (Module.finrank ℚ E) s) :
    rowValue B s P f r z h_fill inc h_cand y u ⟨g,.inr (.inr b)⟩ =
      localValue B s P f r z y u g (.inr b) := by
  unfold rowValue localValue
  apply congrArg (f (y,u) g)
  apply congrArg (padded G)
  let w := gridSlotWidth B
  let hw := gridSlotWidth_pos B
  rcases b with c|j
  · let idx := commonFillerIdx A B.a_yg y g c
    let q := (⟨filler G m₁ (fillerCount A B.a_yg) (r,idx), h_fill idx⟩ :
      {i // i₀ < i})
    have he : w q.1 = (Pattern.common (symPatterns A y g)).width
        (Pattern.common_lt (symPatterns A y g) B.hr_ord (mesh_start A.m _ B.hT)) c := by
      dsimp [w,q,idx]
      rw [gridSlotWidth_filler]
      unfold fillerWidth commonFillerIdx
      rw [Equiv.symm_apply_apply]
      rfl
    exact pastOld_filler_eq_interval A.m i₀ (fun j => P.x_pos j.1) w hw q y he
      (slot_pos (symPatterns A y g) (B.a_yg y g) B.hr_ord (mesh_start A.m _ B.hT) s
        (.inr (.inl c)))
  · let idx := runFillerIdx A B.a_yg (PrimeSplit.earlier s j.1) y g j.2.1 j.2.2
    let q := (⟨filler G m₁ (fillerCount A B.a_yg) (r,idx), h_fill idx⟩ :
      {i // i₀ < i})
    have he : w q.1 = (B.a_yg y g).width s j := by
      dsimp [w,q,idx]
      rw [gridSlotWidth_filler]
      unfold fillerWidth runFillerIdx
      rw [Equiv.symm_apply_apply]
      rfl
    have ht : (PrimeSplit.earlier s j.1).val < s.val := j.1.isLt
    unfold Placement.placed
    simp only [anchor, Sum.elim_inr, runMap, GridPassEnv.tWrapped, ht, ↓reduceIte]
    exact pastOld_filler_eq_interval A.m i₀ (fun j => P.x_pos j.1) w hw q y he
      (slot_pos (symPatterns A y g) (B.a_yg y g) B.hr_ord (mesh_start A.m _ B.hT) s
        (.inr (.inr j)))

theorem past (h_c : i₀ < candidate G m₁ (fillerCount A B.a_yg) (r, z)) :
    value f (P.step1Passes r s ++ [P.step2Pass r z s]) =
      ∑ y : Parts X Z, ∑ u : Fin n_kit, ∑ b : RowOldFiberTag B s true y,
        rowValue B s P f r z h_fill true (fun _ => h_c) y u b := by
  rw [append, singleton, step1 B s P f r z h_fill true (fun _ => h_c), step2]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  unfold RowOldFiberTag
  erw [← Finset.sum_add_distrib, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun g _ => ?_
  symm
  erw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  symm
  erw [Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) ?_ ?_)
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [active]; rfl
  · refine Finset.sum_congr rfl fun b _ => ?_
    exact (lower B s P f r z h_fill true (fun _ => h_c) y u g b).symm

theorem live :
    value f (P.step1Passes r s ++ [P.step2Pass r z s]) =
      ∑ y : Parts X Z, ∑ u : Fin n_kit,
        ((∑ b : RowOldFiberTag B s false y,
          rowValue B s P f r z h_fill false (fun h => Bool.noConfusion h) y u b) +
         ∑ g : Gal(E/ℚ), ∑ b : ↥(symActive A y g s), activeValue B P f r z y u g b.1) := by
  rw [append, singleton, step1 B s P f r z h_fill false (fun h => Bool.noConfusion h), step2]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  unfold RowOldFiberTag
  erw [← Finset.sum_add_distrib, Fintype.sum_sigma, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  symm
  erw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  symm
  erw [Fintype.sum_sum_type]
  rw [add_assoc, add_comm (∑ _ : ↥(symActive A y g s), _)]
  have he : (∑ a : (if false = true then ↥(symActive A y g s) else PEmpty),
      rowValue B s P f r z h_fill false (fun h => Bool.noConfusion h) y u
        ⟨g,.inr (.inl a)⟩) = 0 :=
    Finset.sum_eq_zero (fun a _ => a.elim)
  erw [he,zero_add]
  refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) ?_ ?_)
  · refine Finset.sum_congr rfl fun b _ => ?_
    exact (lower B s P f r z h_fill false (fun h => Bool.noConfusion h) y u g b).symm
  · refine Finset.sum_congr rfl fun b _ => ?_
    exact active B s P f r z y u g b

end MarkSum
end
end Erdos137.FinalSheetAssembly
#print axioms Erdos137.FinalSheetAssembly.MarkSum.live
#print axioms Erdos137.FinalSheetAssembly.MarkSum.past
