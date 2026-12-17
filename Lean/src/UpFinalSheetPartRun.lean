import UpFinalSheetPartRows
import UpFinalSheetPartOld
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
section
variable {K ι P Q : Type} [Field K] [NumberField K] [Fintype ι]
    {t : ℝ} {n : ℕ} {p : Q → P → Fin n → ι}
    (f : ι → Gal(K/ℚ) → Band → R)

def single (a : Pass K ι p t) : R :=
  ∑ b : PassNewTag a, f (passNewKey a b) (passNewAct a b) (passNewBand a b)
def value (ds : List (Pass K ι p t)) : R :=
  ∑ b : ListPassTag ds, f (listPassKey ds b) (listPassAct ds b) (listPassBand ds b)

theorem append (d e : List (Pass K ι p t)) :
    value f (d ++ e) = value f d + value f e := by
  unfold value
  rw [← Equiv.sum_comp (listPassTagAppend d e), Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun b _ => ?_
    obtain ⟨h₁,h₂,h₃⟩ := listPassTagAppend_specs d e (.inl b)
    rw [h₁,h₂,h₃]; rfl
  · refine Finset.sum_congr rfl fun b _ => ?_
    obtain ⟨h₁,h₂,h₃⟩ := listPassTagAppend_specs d e (.inr b)
    rw [h₁,h₂,h₃]; rfl

theorem empty : value f ([] : List (Pass K ι p t)) = 0 := by
  letI : IsEmpty (ListPassTag ([] : List (Pass K ι p t))) := inferInstanceAs (IsEmpty PEmpty)
  simp [value]

theorem singleton (a : Pass K ι p t) : value f [a] = single f a := by
  let e : PassNewTag a ≃ ListPassTag [a] :=
    { toFun := fun b => Sum.inl b
      invFun := fun b => Sum.elim id PEmpty.elim b
      left_inv := fun _ => rfl
      right_inv := by rintro (b|b); exact rfl; exact b.elim }
  exact (e.sum_comp _).symm

theorem pmap {α : Type} [DecidableEq α] {c : α → Prop}
    (a : ∀ x, c x → Pass K ι p t)
    (L : List α) (h : ∀ x ∈ L, c x) (hnd : L.Nodup) :
    value f (L.pmap a h) = ∑ x : {x // x ∈ L}, single f (a x.1 (h x.1 x.2)) := by
  unfold value single
  rw [← Equiv.sum_comp (listPassTagPmapSubtype c a L hnd h), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun b _ => ?_
  obtain ⟨h₁,h₂,h₃⟩ := listPassTagPmapSubtype_specs c a L hnd h ⟨x,b⟩
  rw [h₁,h₂,h₃]
end

variable
    {E J_sym : Type} [Field E] [NumberField E] [Fintype J_sym] [IsGalois ℚ E]
    {X Z M n_coord G m₁ n_kit D_alloc : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M}
    {t_mesh : ℝ} {V U : J_sym → Actual E} {fee : J_sym → ℝ}
    {D_leaf : ∀ i, LeafData hζ t_mesh X Z (V i) (fee i)}
    {A : Arrangement hζ V U fee D_leaf} {C_alloc C₀ : ℝ} {T_supp : Finset (FinPlace E)}
    (B : GridAllocBase A n_coord G m₁ n_kit C_alloc C₀ D_alloc T_supp)
    (s : Fin (Fintype.card J_sym + 1))
abbrev High (y : Parts X Z) (g : Gal(E/ℚ)) :=
  Σ j : {j : Fin (Fintype.card J_sym) // s.val ≤ j.val},
      Fin ((B.a_yg y g).n j.1) × Fin (Module.finrank ℚ E)
def queue :=
  (List.finRange (fillerCount A B.a_yg)).reverse.filter
      (fun idx => decide (s < fillerGrp A B.a_yg idx))

def enqueue (x : Σ y, Σ g, High B s y g) : {i // i ∈ queue B s} :=
  ⟨runFillerIdx A B.a_yg x.2.2.1.1 x.1 x.2.1 x.2.2.2.1 x.2.2.2.2, by
    apply List.mem_filter.mpr
    refine ⟨by simp, decide_eq_true ?_⟩
    rw [fillerGrp_runFillerIdx]
    exact Nat.lt_succ_of_le x.2.2.1.2⟩

def queueEquiv : (Σ y, Σ g, High B s y g) ≃ {i // i ∈ queue B s} :=
  Equiv.ofBijective (enqueue B s) (by
    constructor
    · rintro ⟨y,g,⟨j,hj⟩,i,d⟩ ⟨z,k,⟨l,hl⟩,p,q⟩ he
      have h := (eFiller A B.a_yg).injective (congrArg Subtype.val he)
      have hjl : j = l := Fin.succ_injective _ (Sigma.mk.inj h).1
      subst l
      have h₁ := eq_of_heq (Sigma.mk.inj h).2
      have hyz : y = z := (Sigma.mk.inj h₁).1
      subst z
      have h₂ := eq_of_heq (Sigma.mk.inj h₁).2
      have hgk : g = k := (Sigma.mk.inj h₂).1
      subst k
      have h₃ := eq_of_heq (Sigma.mk.inj h₂).2
      rcases Prod.mk.inj h₃ with ⟨rfl,rfl⟩
      rfl
    · rintro ⟨idx,hm⟩
      have ht : s < fillerGrp A B.a_yg idx := of_decide_eq_true (List.mem_filter.mp hm).2
      unfold fillerGrp at ht
      rcases he : (eFiller A B.a_yg).symm idx with ⟨grp,y,g,b⟩
      rw [he] at ht
      cases grp using Fin.cases with
      | zero => exact False.elim (not_lt_of_ge (Fin.zero_le s) ht)
      | succ j =>
        have hj : s.val ≤ j.val := Nat.le_of_lt_succ ht
        refine ⟨⟨y,g,⟨j,hj⟩,b⟩, Subtype.ext ?_⟩
        exact (congrArg (eFiller A B.a_yg) he.symm).trans ((eFiller A B.a_yg).apply_symm_apply idx))

variable (P : GridPassEnv B)
    (f : Parts X Z × Fin n_kit → Gal(E/ℚ) → Band → R)
    (r : Fin G) (z : Fin m₁)
    {i₀ : Fin (G * (m₁ + fillerCount A B.a_yg))}
    (h_fill : ∀ idx : Fin (fillerCount A B.a_yg),
      i₀ < filler G m₁ (fillerCount A B.a_yg) (r, idx))
    (inc : Bool)
    (h_cand : inc = true → i₀ < candidate G m₁ (fillerCount A B.a_yg) (r, z))

def rowValue (y : Parts X Z) (u : Fin n_kit) (tag : RowOldFiberTag B s inc y) : R :=
  f (y,u) (rowOldFiberAct tag) (padded G (Past.old A.m i₀ (fun j => P.x_pos j.1)
    (gridSlotWidth B) (gridSlotWidth_pos B) (rowOldFiberSlot B r z h_fill s inc h_cand y tag)))

theorem step1 : value f (P.step1Passes r s) =
    ∑ y : Parts X Z, ∑ u : Fin n_kit, ∑ g : Gal(E/ℚ), ∑ b : High B s y g,
      rowValue B s P f r z h_fill inc h_cand y u ⟨g,.inl b⟩ := by
  unfold GridPassEnv.step1Passes
  rw [pmap _ _ _ _ (by simp [List.Nodup.filter, List.nodup_finRange])]
  erw [← Equiv.sum_comp (queueEquiv B s), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun y _ => ?_
  erw [Fintype.sum_sigma, Finset.sum_comm (s := (Finset.univ : Finset (Fin n_kit)))]
  refine Finset.sum_congr rfl fun g _ => ?_
  erw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n_kit)))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rcases b with ⟨⟨j,hj⟩,i,d⟩
  let idx := runFillerIdx A B.a_yg j y g i d
  have hgrp : 0 < fillerGrp A B.a_yg idx := by
    rw [fillerGrp_runFillerIdx]; exact Fin.succ_pos j
  have hs : (eFiller A B.a_yg).symm idx = ⟨j.succ, y, g, (i, d)⟩ := Equiv.symm_apply_apply _ _
  change single f (P.step1PassAt r idx hgrp) = _
  unfold single
  rw [← Equiv.sum_comp (step1PassTagEquiv P r idx hgrp hs)]
  refine Finset.sum_congr rfl fun u _ => ?_
  obtain ⟨h₁,h₂,h₃⟩ := step1PassTagEquiv_specs P i₀ r idx (h_fill idx) hgrp hs u
  rw [h₁,h₂,h₃]
  rfl

variable [Nonempty (Parts X Z)]
def localValue (y : Parts X Z) (u : Fin n_kit) (g : Gal(E/ℚ))
    (b : LocalSlots (symPatterns A y g) (B.a_yg y g) s) : R :=
  f (y,u) g (padded G (placed (symPatterns A y g) (B.a_yg y g) B.hr_ord
    (mesh_start A.m (symActive A y g) B.hT) s (Real.log (portion y))
    (P.x_pos (candidate G m₁ (fillerCount A B.a_yg) (r, z))) (P.tWrapped r z s y g) b))

theorem step2 : single f (P.step2Pass r z s) =
    ∑ y : Parts X Z, ∑ u : Fin n_kit, ∑ g : Gal(E/ℚ), ∑ b, localValue B s P f r z y u g b := by
  unfold single
  rw [← Equiv.sum_comp (step2PassTagEquiv P r z s), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun b _ => ?_
  obtain ⟨h₁,h₂,h₃⟩ := step2PassTagEquiv_specs P r z s y u g b
  rw [h₁,h₂,h₃]
  rfl

end MarkSum
end
end Erdos137.FinalSheetAssembly
#print axioms Erdos137.FinalSheetAssembly.MarkSum.step1
#print axioms Erdos137.FinalSheetAssembly.MarkSum.step2
