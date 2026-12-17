import ScalarEntries

namespace Erdos137.Scalar.Sink
open Erdos137.Relative Setting NumberField
open scoped Classical
noncomputable section

namespace Family
variable {G K M : Type} [Field K] {X : ℕ} (F : Family G K M X) (r w : ℕ)

def Receipts (Z : ℕ) (p : F.Table) : Prop :=
  ∀ m, let N := r*w
       let B := (F.slice m).setting (F.A m) (F.det m)
       let U := F.unit r w m
       ∃ (us vs : List (U.U →ₗ[K] Space K N))
         (ts xs ys : List ((F.J m × Cell X) × ℕ → Submodule K (Space K N))),
         Route U.input ⊤ ⊥ us ts ∧ Route U.input ⊤ ⊥ vs (xs ++ B.levels N N N :: ys) ∧
         (∀ T ∈ ts, Supply (F.slice m).chart N Z T) ∧
         (∀ T ∈ xs ++ ys, Supply (F.slice m).chart N Z T) ∧
         ts.length = 1+r*(2*Fintype.card (F.J m)) ∧ xs.length+ys.length = r*(2*Fintype.card (F.J m)) ∧
         (ts.map prodCost).sum - ((xs ++ ys).map prodCost).sum = p m ∧
         ∀ (e : Energy (Space K N)) (x : U.U),
           Chain.work e vs x ≤ 4^(r*(2*Fintype.card (F.J m)))*Chain.work e us x

theorem receipts (Z : ℕ) (hz : 32*(r*w) ≤ Z) : F.Receipts r w Z (F.values r w) := by
  intro m
  exact ((F.slice m).envelope (F.A m) (F.det m)).account r w Z
    ((F.slice m).cap (F.A m) (F.det m) _ _ hz)

variable [Fintype G]

theorem core_budget (hx : 9 ≤ X) (hr : 0 < r) (σ : G → G) (hσ : F.Compatible σ) :
    let n := 2*(r*w)
    let g := (Fintype.card G:ℝ)
    (Core.graph σ X).evaluate (F.joined (F.values r w)) ≤
      2*g*(n+1)*n^2*(Trace.profile X).A + index n/2*(g*Mixed.archCost) +
        Core.mesh r*(2*g)*index n := by
  refine Core.budget σ hx r w hr _ ?_ ?_
  · rintro ⟨g,b,s⟩
    exact F.straight r w σ g b s s
  · rintro ⟨e,g,b,s,t⟩
    cases e
    · exact F.reversed r w σ hσ g b s t
    · exact F.straight r w σ g b s t

end Family

namespace Cyclotomic
variable {E F : Type} [Field E] [NumberField E] {M X : ℕ} [NeZero M]
  {ζ : E} (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime) (hx : (X:ℝ) < M-1)
  [Field F] [NumberField F] [Algebra F E]
  [IsGalois ℚ E] [IsGalois F E] [IsTotallyReal F] (hF : Module.finrank ℚ F = 2)
  (Y : ℝ) (A : Gal(E/F) × Bool → Matrix (Fin 2) (Fin 2) E) (hd : ∀ j, (A j).det ≠ 0)

def partner (F : Type) [Field F] [NumberField F] [Algebra F E]
    [IsGalois F E] [IsTotallyReal F] (φ : E →+* ℂ) (g : Gal(E/F)) :=
  (selected_conjugation F φ).exists.choose * g

theorem compatible (ho : M%2=1) (φ : E →+* ℂ) :
    (family hζ hm hx hF Y A hd).Compatible (partner F φ) := by
  let c := (selected_conjugation F φ).exists.choose
  have hc : ComplexEmbedding.IsConj φ (c.restrictScalars ℚ) :=
    (selected_conjugation F φ).exists.choose_spec
  intro m j
  change Fiber hζ hF m at j
  let z := (partner F φ j.val.1,j.val.2)
  have h : baseEquiv hF z = c.restrictScalars ℚ * baseEquiv hF j.val :=
    (baseEquiv_conj hF hc j.val).symm
  obtain ⟨hg,hs⟩ := owner_conj hζ hm.one_lt ho hc (baseEquiv hF j.val)
  rw [← h] at hg hs
  let k : Fiber hζ hF m := ⟨z,hg.trans j.property⟩
  exact ⟨k,rfl,Ne.symm hs⟩

end Cyclotomic
end
end Erdos137.Scalar.Sink
