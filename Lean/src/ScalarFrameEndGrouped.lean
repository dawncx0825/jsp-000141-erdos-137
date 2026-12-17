import ScalarFrameEndGrowth
namespace Erdos137.Scalar.Frame.Cold.Prior.Output
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets Shadow Alphabet Profile
open scoped Classical BigOperators
noncomputable section
variable {K ι P Q Z : Type} [Field K] [NumberField K]
    {S : ι → Sector} {t e h : ℝ} {n d : ℕ} {p : Q → P → Fin n → ι}
    {H : Q → ℝ} {I : P → Fin n → Sector} {T : Finset P} {J : Sector}
    {weight : P → ℝ}
    {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}

open Real (log)
variable [Fintype ι] (u : Tape K ι S t) (M : ScaledModel v κ)
    {R : ℝ} {A : Type} [Fintype A] {D : A → Type} [∀ i, Finite (D i)]

def cells {X : Type} [Finite X] [Nonempty X] (N : Env X) (f : ∀ i, X → D i) (h : ℝ) :
    Read M.series (fun _ => N) := univ.sup fun i => Read.tap (up h) (fun _ => f i)

omit [Fintype ι] in
theorem cells_bound {X : Type} [Finite X] [Nonempty X] {N : Env X}
    (f : ∀ i, X → D i) (J : A → Sector) (hf : ∀ i, N.Typed (J i) (f i)) (hh : 0 ≤ h) :
    (cells M N f h).UB ⊥
      (Asymptotic.const M.U (h * ∑ i, (J i).mass * log (Nat.card (D i)))) := by
  simp only [cells,Finset.mul_sum,map_sum]
  refine Read.UB.mono (Read.ub_finset_sup (S:=fun _ => ⊥) ?_) le_rfl (Finset.sup_le fun _ _ => le_rfl)
  intro i _
  rw [← mul_assoc,mul_comm h]
  have hu := Read.tap_ub (A:=fun _ => N) (L:=M.series) (up h) 0 (.of_forall fun _ => hf i)
  simp only [Read.tap_zero,temp_up,temp_zero,sub_zero,max_eq_left hh,Sector.width_const,
    Asymptotic.mk_const] at hu
  refine hu.weaken (Asymptotic.const_le.mpr (mul_le_mul_of_nonneg_left
    (Real.log_le_log ?_ (Nat.cast_le.mpr (Set.ncard_le_card _)))
    (mul_nonneg (J i).mass_pos.le hh)))
  exact Nat.cast_pos.mpr ((Set.ncard_pos (Set.finite_range _)).mpr (Set.range_nonempty _))

/-- A codeword can mix every coordinate within a leaf. The alphabet
is counted once, with no loss from the sizes of the projections. -/
theorem Tape.grouped (f : ∀ i, u.X → D i) (J : A → Sector)
    (hf : ∀ i, u.A.Typed (J i) (f i)) (hh : 0 ≤ h)
    (hsep : ∀ x y, (∀ i, f i x = f i y) → ∀ j, u.f j x = u.f j y) :
    (u.leaves M h).UB ⊥
      (Asymptotic.const M.U (h * ∑ i, (J i).mass * log (Nat.card (D i)))) := by
  refine (cells_bound M f J hf hh).mono (Read.le_iff.mpr fun W z hz => ?_) le_rfl
  have h₀ : W.At (up h) (fun k w i => f i (z k w)) :=
    World.at_pi.mpr fun i => (World.sees_tap.mp
      ((World.sees_finset_sup.mp hz).2 i (mem_univ i))).2
  refine World.sees_finset_sup.mpr ⟨hz.assigns,fun j _ =>
    World.sees_tap.mpr ⟨hz.assigns,h₀.of_factors ?_⟩⟩
  exact .of_forall fun k x y he => hsep _ _ (congrFun he) j

variable (a : Pass K ι p t) (ds : List (Pass K ι p t))
set_option maxHeartbeats 1100000 in
theorem Tape.paid_append (hh : 0 ≤ h)
    (hu : (u.leaves M h).UB ⊥ (Asymptotic.const M.U (h*(R+u.length)))) :
    ((append u a).leaves M h).UB ⊥
      (Asymptotic.const M.U (h*(R+(append u a).length))) := by
  let f := fun j => fun z : u.X × Letters a.s => z.2 j
  have hf : ∀ j, (u.A.prod (alphabet a.s S)).Typed (S j) (f j) :=
    fun j _ _ he => he.2 j le_rfl
  have h₁ := cells_bound M f S hf hh
  have h₂ := (hu.comap (.of_forall fun _ => Env.local_fst (B:=alphabet a.s S))).sup h₁
  rw [Read.comap_bot (.of_forall fun _ => Env.local_fst),sup_bot_eq,← map_add] at h₂
  refine (h₂.weaken (Asymptotic.const_le.mpr ?_)).mono ?_ le_rfl
  · let r := fun (I : Sector) (D : Band) => I.mass * D.len
    change _ ≤ h*(R + accumulated (append u a) r)
    rw [accumulated_append,← add_assoc,← mul_add]
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (sum_le_sum fun j _ => ?_)) hh
    rw [(a.s j).digit_card a.tiles.f,Nat.cast_pow,Real.log_pow]
    have hp : 1 < (a.v.resPrime.val:ℝ) := by exact_mod_cast a.v.resPrime.property.one_lt
    have hb := sum_le_sum (s:=univ) fun i _ =>
      covered_period hp (a.tiles.B j i) (a.tiles.cover j i)
    rw [sum_const,card_univ,nsmul_eq_mul] at hb
    simpa only [Finset.mul_sum,r] using mul_le_mul_of_nonneg_left hb (S j).mass_pos.le
  refine Read.le_iff.mpr fun W z hz => ?_
  obtain ⟨ho,hn⟩ := World.sees_sup.mp hz
  have hl := ((World.sees_comap (.of_forall fun _ => Env.local_fst)).mp ho).2
  refine World.sees_finset_sup.mpr ⟨hz.assigns,fun j _ => World.sees_tap.mpr ⟨hz.assigns,?_⟩⟩
  have hd := (World.sees_tap.mp ((World.sees_finset_sup.mp hn).2 j (mem_univ j))).2
  exact ((u.leaves_at hl j).pair hd).map (fun _ b => (a.s j).put b.1 b.2)

theorem Tape.paid_play (hh : 0 ≤ h)
    (hu : (u.leaves M h).UB ⊥ (Asymptotic.const M.U (h*(R+u.length)))) :
    ((play u ds).leaves M h).UB ⊥
      (Asymptotic.const M.U (h*(R+(play u ds).length))) := by
  induction ds generalizing u with
  | nil => exact hu
  | cons a ds ih => exact ih (append u a) (u.paid_append M a hh hu)

end
end Erdos137.Scalar.Frame.Cold.Prior.Output
open Erdos137.Scalar.Frame.Cold.Prior.Output
#print axioms Tape.grouped
#print axioms Tape.paid_play
