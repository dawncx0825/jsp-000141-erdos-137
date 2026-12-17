import GeomPartitionQ
import GeomDue

/- Separate the actual Hermite quadratic cost. No bound is required
   on a joint eigenvalue or on the ordinary affine corrections. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Gather
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice WindowPrice.Mux Finset Hermite Real NumberField Filter
open scoped Classical BigOperators Topology
variable {E X D : Type} [Field E] [NumberField E] {A : Env X}
  (G : Joint.Plan E A) [Fintype D] [DecidableEq D] (P : Mux E A Unit D 1)
  (g : Factor) {n : ℕ} {κ M ε : ℝ}
  (hk : 0 < κ) (C : ℝ) (v : InfinitePlace E)

section
variable {Ω : Type} [Fintype Ω] {Z : Paths G D n → Paths G D n → ℂ}
  (hs : Separated (partition G D n) Z) (W : Ω → Paths G D n → ℂ)

def blockCost (m : Mark G) :=
  (𝔼 x, Q (sectionZ (partition G D n) Z (.inr m)) (hs.local_strict (.inr m))
    (Hermite.restrict (partition G D n) (W x) (.inr m))) / 2

theorem bill_split (hz : ∀ s : Strand G D n, Z (path G s) (path G s) = 0) :
    (𝔼 x, Q Z hs.strict (W x) / 2) =
      (∑ s : Strand G D n, (𝔼 x, ‖W x (path G s)‖^2)/2) + ∑ m, blockCost G hs W m := by
  have hh (s : Strand G D n) (x : Ω) :
      Q (sectionZ (partition G D n) Z (.inl s)) (hs.local_strict (.inl s))
        (Hermite.restrict (partition G D n) (W x) (.inl s)) = ‖W x (path G s)‖^2 := by
    have he : sectionZ (partition G D n) Z (.inl s) = fun _ _ => 0 := by
      funext i j
      exact hz s
    have aux {I : Type} [Fintype I] (Z : I → I → ℂ) (hZ : Strict Z)
        (a : I → ℂ) (h : Z = fun _ _ => 0) : Q Z hZ a = ∑ i, ‖a i‖^2 := by
      subst Z
      exact zero_Q a
    rw [aux _ _ _ he]
    change (∑ _ : Unit, ‖W x (path G s)‖^2) = _
    simp
  simp_rw [hs.split,Fintype.sum_sum_type,hh,add_div,Finset.sum_div,expect_add_distrib,
    expect_sum_comm]
  simp only [blockCost,div_eq_mul_inv,← expect_mul]

end

variable [Fintype X] [Nonempty X]
attribute [local instance] seedFinite signalFinite noiseFinite

def allowance (D : Type) [Fintype D] [DecidableEq D] (n : ℕ) (ε : ℝ) :=
  ε / ((Fintype.card (Strand G D n) : ℝ) + 1)

omit [Fintype X] [Nonempty X] in
theorem allowance_error (n : ℕ) (he : 0 < ε) :
    ∑ _s : Strand G D n, allowance G D n ε ≤ ε := by
  simp only [sum_const,card_univ,nsmul_eq_mul,allowance]
  have a : 0 ≤ (Fintype.card (Strand G D n) : ℝ) := by positivity
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

set_option maxHeartbeats 900000 in
theorem torus_bill (n : ℕ) (he : 0 < ε) :
    ∀ᶠ M : ℝ in atTop, ∀ (b : ℕ) (T : ℝ) (z : (routing G P g n).Vars b → ℂ),
      OnTorus G P g C z κ M (rad G P g hk C v n) →
      ∀ (σ : AlgebraicClosure E →+* ℂ), σ.comp (algebraMap E (AlgebraicClosure E)) = v.embedding →
      ∀ (Z : Paths G D n → Paths G D n → ℂ) (hs : Separated (partition G D n) Z)
        (W : ((G.mux P).grid g n).Assign b → Paths G D n → ℂ) (L : ℝ),
        (∀ s, Z (path G s) (path G s) = 0) →
        (∀ x s, W x (path G s) = output G P g s C z σ T x) →
        (∑ m, blockCost G hs W m) + L ≤ (∑ m, markerDue G P g hk v n m) + ε →
        (𝔼 x, Q Z hs.strict (W x)/2) + L ≤
          (Calibrated.ledger G P hk g n).norm (G.mux P) g (tail G P) v + 2*ε := by
  have hw : 0 < allowance G D n ε := by unfold allowance; positivity
  filter_upwards [eventually_all.mpr (fun s : Strand G D n => ordinary_row G P g s hk C v hw)]
    with M h b T z hz σ hσ Z hs W L hZ hW hm
  rw [bill_split G hs W hZ,balance]
  simp_rw [hW]
  have hh := sum_le_sum (s := univ) fun i _ =>
    (h i b T z hz σ hσ).trans (add_le_add (due_le G P g i v) le_rfl)
  rw [sum_add_distrib] at hh
  linarith only [hh,hm,allowance_error G (D := D) n he]

end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.torus_bill
