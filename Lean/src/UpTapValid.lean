import UpTapPoint
namespace Erdos137.Taps
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Real NumberField Filter Finset Cone ProbeCalculus WindowPrice Profile
open scoped Classical
noncomputable section
variable {K I : Type} [Field K] [NumberField K] [Fintype I]
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {W : World L.series} {c : Cut} {D : Band} {t : ℝ}

open Erdos137.Relative.Joint
variable {X : Type} {A : Env X} {ι : Type} [Fintype ι]

open Erdos137.Relative
open NeutralSubstitution (cooling denominators prime_log_pos)
attribute [local instance] Reading.finite Reading.nonempty
variable [IsGalois ℚ K] [Profiles] [JetAPI K] (P : WindowPrice.System K)
    {f : ℕ → ℝ → ℝ} {R : Reading K} (M : Markers f R)
    (ok : Rows K R.env → Prop)

namespace Family
variable {I' : ι → Type} [∀ i, Fintype (I' i)] [∀ i, DecidableEq (I' i)]
    (Y : ∀ i, Bundle K (I' i) R.env)
    (H : ∀ (_ : FinPlace K) (i : ι), Matrix (I' i) (I' i) (𝓞 K))
    (w : ∀ (_ : FinPlace K) (i : ι), I' i → ℝ)
    (I₀ : Band) (δ : ℝ) (good : FinPlace K → Prop)
    {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i)

def valid (d : ι → ℝ) (σ : Gal(K/ℚ)) (D : Band)
    (U : ∀ i, Matrix (I' i) (I' i) K) : Prop :=
  (∀ i, (U i).det ≠ 0) ∧
  (∀ i (v : InfinitePlace K) k l, v (U i k l) ≤ exp (-(d i * D.hi))) ∧
  (∀ v ∈ R.S, ∀ i, ∃ Q : Matrix (I' i) (I' i) K, U i = Q * conjugate σ (H v i) ∧
    ∀ k l u, D.lo ≤ u → u ≤ D.hi → v.abv (Q k l) ≤ exp (u*w v i l)) ∧
  (∀ v ∉ R.S, ∀ r : ℝ, r ∈ Set.Icc (0:ℝ) 1 →
    (v.resPrime ∈ denominators I₀ D → good v ∧ r = cooling I₀ δ v.resPrime) →
    ∀ L : ScaledModel v R.κ, [L.WindowLaws] → ∀ i,
      point (Y i) σ D (U i) (R.neutral.scale r) r L R.κ_pos)

def fits (d : ι → ℝ) (σ : Gal(K/ℚ)) (D : Band) :=
  ∃ U, valid Y H w I₀ δ good d σ D U

def arranged :=
  R.neutral = M.G.test + taps Y 0 ∧
  (∀ v ∈ R.S, R.flagged v = M.G.test + ∑ i, (Y i).rotated (H v i) (w v i))

variable {n : ℕ} (D' : Gal(K/ℚ) → Fin n → Band)
  (U : ∀ i, Gal(K/ℚ) → Fin n → Matrix (I' i) (I' i) K)

theorem warm (ha : arranged M Y H w)
    (h : ∀ σ j, valid Y H w I₀ δ good d σ (D' σ j) (fun i => U i σ j))
    (v : FinPlace K) (hv : v ∈ R.S) :
    (P.W v R.κ).cost (M.G.test + (rows Y D' U hd).test R.κ_pos) ≤ R.warm P v := by
  unfold Reading.warm
  rw [ha.2 v hv]
  refine (P.W_transfer v R.κ_pos).cost_le fun L => ?_
  rw [Test.read_add,Test.read_add]
  exact sup_le_sup le_rfl (local_flags Y D' U hd R.κ_pos (H v) (w v)
    (fun i σ j => (h σ j).2.2.1 v hv i))

theorem extra (ha : arranged M Y H w)
    (h : ∀ σ j, valid Y H w I₀ δ good d σ (D' σ j) (fun i => U i σ j))
    (v : FinPlace K) (hv : v ∉ R.S) (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (hh : ∀ l, v.resPrime ∈ denominators I₀ ((rows Y D' U hd).D l) →
      good v ∧ r = cooling I₀ δ v.resPrime)
    (L : ScaledModel v R.κ) [L.WindowLaws] :
    ((M.G.test + (rows Y D' U hd).test R.κ_pos).scale r).read L ≤
      (R.neutral.scale r).read L := by
  rw [map_add,Test.read_add]
  apply sup_le
  · rw [ha.1,map_add,Test.read_add]
    exact le_sup_left
  refine scaled_le Y D' U hd R.κ_pos _ _ fun i σ j => ?_
  by_cases hi : Nonempty (I' i)
  · obtain ⟨k⟩ := hi
    obtain ⟨l,hl⟩ := listed Y D' U hd i k σ j
    exact (h σ j).2.2.2 v hv r hr (by rw [← hl]; exact hh l) L i
  · exact fun _ _ _ k => False.elim (hi ⟨k⟩)

end Family
end
end Erdos137.Taps
#print axioms Erdos137.Taps.Family.warm
#print axioms Erdos137.Taps.Family.extra
