import GeomFed

/- Algebraic local corrections may use both the incoming letter and
   its complex conjugate. Conjugation on the roots is inversion,
   with the same formula at every extension of the embedding. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Clock
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor ProbeCalculus Profile WindowPrice WindowPrice.Mux Filter Finset Cascade Prelude
open scoped Classical
variable {K X D I : Type} [Field K] [Fintype D] [DecidableEq D] {A : Env X}
    (c : I ↪ D) (P : Mux K A Unit D 1) (g : Factor)
    {n q : ℕ} {T u B r₀ M : ℝ}
    {γ : Selected c n → Fin (n+1+1) → ℝ}
    (b : ∀ p, Bounds (P.grid g n) p.val (γ p) u B r₀)
    (ht : ∀ p : Selected c n, Late (P.grid g n) p.val u B T)
    (p k : Live c n q) (j : Fin (n+1)) (hj : k.val.2.val = j.val+1)
    [NumberField K] {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
    {S : Mux.Schedule (P.grid g n) v κ} (R : S.Run T L)
    [Finite X] [Nonempty X] {a : Sector} {V : Read L.series R.env} [Profiles]
    (σ : K →+* K) (flip : Bool)

open NumberField
def signSeed (F : Type) [Field F] [CharZero F] [IsAlgClosed F] (flip : Bool)
    {l : ℝ} (y : Seed l) : F :=
  if flip then (Seed.value F y)⁻¹ else Seed.value F y

omit [Profiles] in
theorem signSeed_int (F : Type) [Field F] [CharZero F] [IsAlgClosed F]
    {l : ℝ} (y : Seed l) : IsIntegral ℤ (signSeed F flip y) := by
  unfold signSeed
  split
  · obtain ⟨m,hm,he⟩ := (Seed.value_finOrder F y).exists_pow_eq_one
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    have hi : (Seed.value F y)⁻¹ = Seed.value F y ^ r :=
      inv_eq_of_mul_eq_one_right (by rwa [← pow_succ'])
    rw [hi]
    exact (Seed.value_integral F y).pow _
  exact Seed.value_integral F y

def atomValue (t : L.ι) (x : X) (y : Seed (R.b t.1)) :=
  R.σ (R.e (σ (((P.grid g n).win k.val.1.val).x x)) + signSeed R.F flip y)

def atom : Lift L R.Data := fun t x =>
  atomValue c P g k R σ flip t (x.1 ((P.grid g n).page k.val.1.val j)) (x.2 (tapAt c P g k j))

omit [Finite X] [Nonempty X] [Profiles] in
theorem atom_clean (hk : ((P.grid g n).win k.val.1.val).cut = .full a) :
    Bracket.Clean R a (atom c P g k j R σ flip) := by
  have hc : ((P.grid g n).core k.val.1.val).val ≤ a := (congrArg Cut.J hk).le
  rw [Bracket.Clean,L.eventually_iff]
  apply Eventually.of_forall
  intro i
  have hs : ∀ᶠ z in LocalModel.U L.B, ∀ y : Seed (R.b i),
      R.σ (signSeed R.F flip y) ∈ (L.lab i).S z := by
    refine eventually_all.mpr fun y => (L.lab i).eventually_mem_S ?_
    exact (L.lab i).mem_O_of_isIntegral ((signSeed_int flip R.F y).map R.σ.toIntAlgHom)
  filter_upwards [hs] with z hz
  constructor
  · intro x y h
    have hh := ((P.grid g n).win k.val.1.val).typed
    rw [hk] at hh
    unfold atom atomValue
    rw [hh (h.1 _),h.2 (tapAt c P g k j) hc]
  intro x
  rw [atom,atomValue,map_add,← RingHom.comp_apply,R.emb]
  refine add_mem ?_ (hz _)
  let w := ((P.grid g n).win k.val.1.val).x (x.1 ((P.grid g n).page k.val.1.val j))
  exact L.emb_mem (⟨σ w,w.property.map σ.toIntAlgHom⟩ : 𝓞 K) _ _

variable {α : Type} {w : α → ℝ} (W : Chart L w) (Q : MvPolynomial α K)

def feed : Lift L R.Data := fun t x =>
  MvPolynomial.eval₂Hom L.emb (W.x t.1) Q * atom c P g k j R σ flip t x

include hj in
set_option maxHeartbeats 850000 in
theorem feed_fed (hk : ((P.grid g n).win k.val.1.val).cut = .full a)
    (hn : S.h = 1) (hv : Bracket.cap R ≤ V) (hm : M ≤ B/2*r₀)
    (hi : ∀ d ∈ Q.support, v.abv (Q.coeff d) ≤ 1)
    (hs : High w (Cascade.D (profile c P g b ht p.val.1).column (p.val.2.val+1) - M) Q) :
    Bracket.Fed R V a ((profile c P g b ht p.val.1).G p.val.2.val)
      (feed c P g k j R σ flip W Q) := by
  let z := (b p.val.1).fit (ht p.val.1)
  have h₀ : 0 < Cascade.D (profile c P g b ht p.val.1).column (p.val.2.val+1) - M :=
    lt_of_lt_of_le (mul_pos z.budget (z.positive.trans_le (z.lower _)))
      (z.net_score (Nat.succ_lt_succ p.val.2.isLt) hm)
  have hc := atom_clean c P g k j R σ flip hk
  have ht' := W.reduce hs h₀ hi
  constructor
  · filter_upwards [hc,ht'] with t ha he
    exact ⟨fun _ _ h => congrArg (_ * ·) (ha.1 h), fun x => mul_mem he.1 (ha.2 x)⟩
  let f (t : L.ι) (x : X) (y : Seed (R.b t.1)) := L.red t (atomValue c P g k R σ flip t x y)
  have hf : ∀ᶠ t in L.U, (R.env t).Typed a (letter c P g k j R f t) :=
    hc.mono fun t h _ _ h' => congrArg (L.red t) (h.1 h')
  apply (funded_poly c P g b ht p k j hj R f (cut := .full a) hn hv hf hm W Q hi hs).congr
  filter_upwards [hc,ht'] with t ha he
  funext x
  rw [← he.2]
  exact ((L.lab t.1).red_mul he.1 (ha.2 x)).symm

end Erdos137.Relative.Multiplex.Clock
#print axioms Erdos137.Relative.Multiplex.Clock.feed_fed
