import UpChebEdgePrice

namespace Erdos137.Calibration.Edge
open NumberField Finset Erdos137.Scalar.Frame Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone WindowPrice Profile
open scoped Classical BigOperators
noncomputable section

variable {K σ Λ α β : Type} [Field K] [NumberField K] {G n b : ℕ}
local notation "wd" => (fun _ : Fin G => n)

/-- A context belongs to a history, not to its matrix or ordered depth test.
Different levels need not even have the same underlying finite type. -/
structure Packets (K Λ : Type) [Field K] [NumberField K] (G n b : ℕ) where
  Y : Type
  [fin : Fintype Y]
  [ne : Nonempty Y]
  A : Env Y
  c : Fin b → Cut
  Φ : Fin b → ((Fin G → Fin n) → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K)
  typed : ∀ u i, A.Typed (c u).J (datum (m:=fun _ : Fin G => n) (Φ u) i)
  T : Λ → Test K A
  ω : ℝ
  base : Λ → ℝ

attribute [instance] Packets.fin Packets.ne
variable [IsGalois ℚ K] [Profiles] (P : History G σ → Packets K Λ G n b)
  (W : WindowPrice.System K)

def pay (x : State K σ G n) (l : Λ) :=
  let a := P x.history
  measured (m:=wd) x.mat a.c a.Φ a.typed (a.T l) W a.ω (a.base l)

def Comparison (B H D ρ : ℝ) :=
  ∀ (p : Fin G) (x : State K σ G n), Valid B H p.val x → ∀ (s : σ) (l : Λ),
    pay P W x l (depth D x.step) - ρ ≤ pay P W (x.basal p s) l (depth D x.step)

variable (C : Menu K α β σ G n) (k : Λ → ℕ) {B H D ρ : ℝ}

theorem advance (hC : Comparison P W B H D ρ)
    (i : ℕ) (_ : i < G) (x : State K σ G n) (hx : Valid B H i x)
    (y z : State K σ G n) (e : child B H i x y z) :
    Valid B H (i+1) z ∧ y.step = x.step ∧ C.rates k y = C.rates k x ∧
      ∀ l, pay P W x l (depth D x.step) - ρ ≤ pay P W y l (depth D x.step) := by
  obtain ⟨p,rfl,s,M,h,hs,rfl,rfl⟩ := e
  exact ⟨hx.install rfl hs,rfl,C.rates_basal p k hx rfl s,hC p x hx s⟩

variable [Fintype Λ] [Nonempty Λ] [NeZero n]

/-- One physical position works simultaneously for all candidates, prefixes
and admissible row insertions. No abstract edge relation is required. -/
theorem selected {g : ℕ} {L R ε δ η : ℝ}
    (hB : 1 ≤ B) (hH : 0 < H) (hg : 1 ≤ (g:ℝ)) (hG : G = g^8)
    (hL : (G:ℝ)*H ≤ L) (hL' : 2*H*((g:ℝ)^2)^3 ≤ L) (hr : 0 ≤ R)
    (ht : ∀ i ≤ G, ∀ x : State K σ G n, Valid B H i x → ∀ l,
      Bounds D x.step (C.rates k x l) (pay P W x l) H ((g:ℝ)^2) L R ε δ)
    (hC : Comparison P W B H D ρ)
    (hgap : 2 * remainder H ((g:ℝ)^2) L R ε δ < (G:ℝ)*η) :
    ∃ p : Fin G, ∃ x : State K σ G n, Valid B H p.val x ∧
      (∀ y z, child B H p.val x y z →
        score State.step (C.rates k) (pay P W) D z ≤
          score State.step (C.rates k) (pay P W) D y + η + ρ) ∧
      ∀ ξ Δ, Extension (child B H) State.step (C.rates k) (pay P W) D p.val x ξ Δ →
        (𝔼 l, Δ l) ≤ Fintype.card (Fin n)*(η+ρ) + ξ := by
  subst G
  obtain ⟨i,hi,x,hx,hh⟩ := calibrated_level (Valid B H) (child B H) State.step
    (C.rates k) (pay P W) hH hg (Fintype.card_fin _) (by simpa using hL)
    hL' hr ⟨_,valid_start hB hH.le⟩ ht (advance P W C k hC) hgap
  exact ⟨⟨i,hi⟩,x,hx,hh⟩

end
end Erdos137.Calibration.Edge
#print axioms Erdos137.Calibration.Edge.selected
