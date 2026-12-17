import UpEnvelope
namespace Erdos137.Up
open NumberField Real Filter Finset OAI.NumberTheory.Transcendence.Arith
open Gauge OAI.NumberTheory.Beal
open NeutralSubstitution (rowHeight rowHeight_nonneg Row Box logBand finitePart finitePart_mean)
open scoped Classical Topology
noncomputable section
variable {K I : Type} [Field K] [NumberField K] [Fintype I]
  (f : I → Row K →ₗ[K] K) (A : Set (FinPlace K))
  (L : Band → Row K → Prop)

/-- The sharp estimate allows a different coefficient at every finite
place. The list of possible linear forms is independent of the band. -/
structure PoleData (D : Band) (s d δ U : ℝ) where
  S : Finset (FinPlace K)
  F : FinPlace K → Box K
  standard : ∀ᶠ v in cofinite, F v = Box.std
  unit : ∀ v, (F v).UnitDet v
  exactAway : ∀ v ∉ A, (F v).Exact v
  vol : FinPlace K → ℝ
  volume : ∀ v : FinPlace K, finitePart S vol v.place ≤ (F v).vol
  enough : 2*((d+δ)*s) ≤ weighted S vol
  mem : ∀ x, x ≠ 0 → (∀ v, (F v).Contains v x) →
    (∀ v : InfinitePlace K, ∀ i, v (x i) ≤ exp (-(d*s))) → L D x
  coarse : ∀ x, x ≠ 0 → (∀ v, (F v).Contains v x) →
    ∃ r : FinPlace K → ℝ, -d*s + weighted S r ≤ U*s ∧
      ∀ v : FinPlace K, log (Gauge.sup v.place x) ≤ finitePart S r v.place
  sharp : ∀ x, x ≠ 0 → (∀ v, (F v).Contains v x) →
    ∃ r : FinPlace K → ℝ, weighted S r ≤ (d-δ)*s ∧ coversRow f S x r

theorem short_rows (hA : A.Finite) {g : ℝ} (hg : 0 < g)
    (restrict : ∀ {D D' : Band} {x}, D' ≤ D → L D x → L D' x)
    {d δ U : ℝ} (hd : 0 < δ)
    (data : ∀ᶠ t in atTop, Nonempty
      (PoleData f A L (logBand (add_pos hg hg) t) (exp t) d δ U)) :
    ∃ N : ℕ, ∀ᶠ t in atTop, ∃ i : Fin N, spansAt L (logBand hg (t+i.val*g+g)) := by
  obtain ⟨C,hC⟩ := control_finite f
  obtain ⟨B,hB⟩ := Box.minkowski A hA
  let k := (Fintype.card I:ℝ)+1
  have hk : 0 < k := by unfold k; positivity
  apply many_bases L hg restrict (a:=δ/k) (b:=U) (c:=C/k) (by positivity)
  filter_upwards [data,(tendsto_exp_atTop.const_mul_atTop hd).eventually
    (eventually_ge_atTop B)] with t ht hB'
  obtain ⟨P⟩ := ht
  obtain ⟨x,hx,hf,hi⟩ := hB P.F P.standard P.unit P.exactAway
    (finitePart_mean P.S P.vol) P.volume (fun _ => le_rfl)
  have hs (v : InfinitePlace K) (i : Fin 2) : v (x i) ≤ exp (-(d*exp t)) := by
    apply (hi v i).trans
    apply exp_le_exp.mpr
    change B - weighted P.S P.vol / 2 ≤ _
    change B ≤ δ * exp t at hB'
    linarith [P.enough]
  refine ⟨x,hx,P.mem x hx hf hs,?_,?_⟩
  · obtain ⟨r,hv,hr⟩ := P.sharp x hx hf
    have h := hC x hx _ hs P.S r hr
    rw [div_mul_eq_mul_div,← sub_div,div_le_iff₀ hk]
    unfold k
    nlinarith [rowHeight_nonneg x]
  · obtain ⟨r,hv,hr⟩ := P.coarse x hx hf
    rw [neg_mul] at hv
    exact (upper_finite P.S x hx _ hs r hr).trans hv

end
end Erdos137.Up
#print axioms Erdos137.Up.short_rows
