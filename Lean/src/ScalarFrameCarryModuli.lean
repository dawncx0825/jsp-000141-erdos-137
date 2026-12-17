import ScalarFrameCarryColumns
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {R F : Type} [CommRing R] [Field F]

variable {K : Type} [Field K] [NumberField K] {δ : 𝓞 K} {I : Type} [Fintype I]
  {n : ℕ}
namespace Context
variable (c : Context K I) (hp : 0 < n) (D : I → ℕ)

structure Moduli (u : Fin n → ℕ) : Prop where
  correct : ∃ a : I → Fin n → ℕ,
    (∀ i j, D i ≤ j.val + n*a i j) ∧ (∀ i, ∑ j, a i j = D i) ∧
    ∀ j, ∏ i, (c.v i).asIdeal ^ a i j = Ideal.span {(u j : 𝓞 K)}

theorem moduli_count (a d : I → ℕ) (u : Fin n → ℕ)
    (hd : ∀ i, d i ≤ n)
    (hu : ∀ j, ∏ i, (c.v i).asIdeal ^ Local.count n (a i) (d i) j =
      Ideal.span {(u j : 𝓞 K)}) :
    c.Moduli (fun i => n*a i + d i) u :=
  ⟨fun i => Local.count n (a i) (d i),
    fun i => Local.count_cover _ _ (hd i),fun i => Local.count_sum _ _ (hd i),hu⟩

variable {u : Fin n → ℕ}

theorem coordinates (h : c.Moduli D u) (x y : Vec K n) :
    c.reduce hp D x = c.reduce hp D y ↔ ∀ j, modO (u j) (x j) = modO (u j) (y j) := by
  obtain ⟨a,hk,ha,hu⟩ := h.correct
  have hx (i : I) : c.reduce hp D x i = c.reduce hp D y i ↔
      ∀ j, x j - y j ∈ (c.v i).asIdeal ^ a i j :=
    Local.coordinates (c.divides i) (c.simple i) hp (a i) (hk i) (ha i) x y
  rw [funext_iff]
  simp only [hx]
  rw [forall_comm]
  refine forall_congr' fun j => ?_
  rw [← sub_eq_zero,← map_sub,modO_eq_zero,← Ideal.mem_span_singleton,← hu,Ideal.prod_eq_iInf_of_pairwise_isCoprime]
  · simp only [Submodule.mem_iInf,mem_univ,forall_true_left]
  intro i _ k _ hik
  exact (Ideal.isCoprime_of_isMaximal (show (c.v i).asIdeal ≠ (c.v k).asIdeal from
    fun he => hik (c.injective (IsDedekindDomain.HeightOneSpectrum.ext he)))).pow

theorem size_of_moduli (h : c.Moduli D u) :
    Nat.card (c.Global hp D) = ∏ j, (u j) ^ Module.finrank ℚ K := by
  let f : Vec K n → ∀ j, ModO K (u j) := fun x j => modO (u j) (x j)
  have hf : Function.Surjective f := fun z =>
    ⟨fun j => (modO_surjective (z j)).choose,
      funext fun j => (modO_surjective (z j)).choose_spec⟩
  let g : c.Global hp D → ∀ j, ModO K (u j) := f ∘ Function.surjInv (c.surj hp D)
  have hg (x : Vec K n) : g (c.reduce hp D x) = f x :=
    funext ((c.coordinates hp D h _ _).mp (Function.surjInv_eq _ _))
  have hbij : Function.Bijective g := by
    constructor
    · intro x y
      obtain ⟨x,rfl⟩ := c.surj hp D x
      obtain ⟨y,rfl⟩ := c.surj hp D y
      rw [hg,hg]
      exact fun hxy => (c.coordinates hp D h x y).mpr (congrFun hxy)
    intro y
    obtain ⟨x,rfl⟩ := hf y
    exact ⟨_,hg x⟩
  rw [Nat.card_congr (Equiv.ofBijective g hbij),Nat.card_pi]
  exact prod_congr rfl fun i _ => ModO.card _ _
end Context

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
