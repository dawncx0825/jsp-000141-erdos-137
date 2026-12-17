import GeomSweepBounds

/- Uniform control before choosing the zoom or the extension of
   the given embedding. -/
noncomputable section
namespace Erdos137.Relative
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice WindowPrice.Mux Finset Hermite NumberField
open scoped Classical BigOperators

theorem Hermite.inject_size {I J : Type} [Fintype I] [Fintype J] (e : I ↪ J)
    (h : Vec I) : size (injectVec e h) = size h := by
  simp only [size,energy,dot_bar]
  rw [sum_inject e]
  · simp
  exact fun j hj => by simp [inj_out e _ hj]

namespace Multiplex.Gather
open Clock
attribute [local instance] seedFinite signalFinite noiseFinite
variable {E X D : Type} [Field E] [NumberField E] {A : Env X}
  (G : Joint.Plan E A) [Fintype D] [DecidableEq D] (P : Mux E A Unit D 1)
  (g : Factor) {n q : ℕ} (m : Mark G) {κ : ℝ} (hk : 0 < κ)
  [Fintype X] (v : InfinitePlace E)

def Trial (n : ℕ) := Σ b : ℕ,
  {τ : AlgebraicClosure E →+* ℂ // τ.comp (algebraMap E (AlgebraicClosure E)) = v.embedding} ×
    ((G.mux P).grid g n).Assign b

def dataAt (q : ℕ) (x : Trial G P g v n) : Vec (Edge G (D := D) m n q) :=
  obs G P g m v x.2.1.val x.2.2

theorem obs_bound (i : Edge G (D := D) m n q) :
    ∃ B : ℝ, ∀ x : Trial G P g v n, ‖dataAt G P g m v q x i‖ ≤ B := by
  let f := ((G.mux P).grid g n).win i.val.1.val
  let B := ∑ y : X, ‖v.embedding (f.x y)‖
  let M := v.embedding ((G.group m.1).signalMean m.2 i.val.1.property.choose)
  have hB : 0 ≤ B := sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨B+1+(‖M‖+1),?_⟩
  rintro ⟨b,⟨τ,hτ⟩,x⟩
  change ‖Device.raw (G.mux P) g (algebraMap E (AlgebraicClosure E)) τ x i -
    v.embedding (origin G m b i)‖ ≤ _
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · have hh (z : E) : τ (algebraMap E (AlgebraicClosure E) z) = v.embedding z :=
      RingHom.congr_fun hτ z
    unfold Device.raw Device.base
    cases i.val.2 using Fin.cases with
    | zero => simp; positivity
    | succ j =>
      rw [Fin.cases_succ,Device.letterAt,map_add,hh]
      exact (norm_add_le ..).trans (add_le_add
        (single_le_sum (s := univ) (f := fun y => ‖v.embedding (f.x y)‖)
          (fun _ _ => norm_nonneg _) (mem_univ _)) (Seed.norm_embedding_value _ _ _).le)
  rw [origin]
  split
  · rw [map_zero,norm_zero]; positivity
  rw [Joint.Batch.center,map_add,map_inv₀,map_natCast]
  refine (norm_add_le ..).trans (add_le_add le_rfl ?_)
  rw [norm_inv,Complex.norm_natCast]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast (Nat.card_pos (α := Seed (b:ℝ))))

theorem local_bound (n q : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (x : Trial G P g v n) (a : disk G P g m hk v n),
      size ((sheet G P g m hk v x.2.1.val x.1 a q).h x.2.2) ≤ B := by
  obtain ⟨B,hB,h⟩ := run_envelope (loader G P g m hk v n q)
    (dataAt G P g m v q) (obs_bound G P g m v)
  refine ⟨B,hB,fun x a => ?_⟩
  rw [sheet,inject_size]
  exact h x

omit [Fintype X] in
theorem start_bound (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : Trial G P g v n,
      size (startVector G P g m x.2.1.val x.1 x.2.2) ≤ B := by
  refine vector_envelope _ fun i => ⟨‖(tipScale G P g m i : ℂ)‖,fun x => ?_⟩
  rw [startVector,norm_mul,Device.lastValue,Seed.norm_embedding_value,mul_one]

end Multiplex.Gather
end Erdos137.Relative
#print axioms Erdos137.Relative.Multiplex.Gather.local_bound
#print axioms Erdos137.Relative.Multiplex.Gather.start_bound
