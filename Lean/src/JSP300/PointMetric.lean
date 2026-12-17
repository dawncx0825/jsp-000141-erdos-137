import JSP300.PointRows
import JSP300.CoverFieldPointDegree
import JSP300.FlagLength
import JSP300.GraphCost
import JSP300.GraphPositive
import JSP300.RowLimit

namespace Erdos364.CoverField
open Real NumberField ArchRoot Stability Quadratic
open scoped ComplexConjugate
noncomputable section

variable {E : Type*} [Field E] [NumberField E] {u : E}

def dualFlag (hu : u^2=3) (v : InfinitePlace E) (ζ : ℂ) (i : Fin 12) : Vec2 :=
  let x := v.embedding (embed hu (basis i).x)
  let y := v.embedding (embed hu (basis i).y)
  ![conj (y-(v.embedding u-ζ)*x),conj (ζ*x-y)]

omit [NumberField E] in
theorem dualFlag_length (hu : u^2=3) (v : InfinitePlace E) {ζ : ℂ}
    (hz : ζ^2-v.embedding u*ζ+1=0) (i : Fin 12) :
    sqLen (dualFlag hu v ζ i) = 2 * (v (2+u))^i.val := by
  let x := v.embedding (embed hu (basis i).x)
  let y := v.embedding (embed hu (basis i).y)
  change ‖conj (y-(v.embedding u-ζ)*x)‖^2+‖conj (ζ*x-y)‖^2 = _
  rw [Complex.norm_conj,Complex.norm_conj,← InfinitePlace.norm_embedding_eq v (2+u)]
  exact flag_norm hu v.embedding hz i

omit [NumberField E] in
theorem dualFlag_cost (hu : u^2=3) (v : InfinitePlace E) {ζ : ℂ}
    (hz : ζ^2-v.embedding u*ζ+1=0) (i : Fin 12) :
    dualFlag hu v ζ i ≠ 0 ∧ log (sqLen (dualFlag hu v ζ i))/2 = flagLog u i v := by
  have hp : 0 < v (2+u) := InfinitePlace.pos_iff.mpr
    (left_ne_zero_of_mul_eq_one (plus_unit hu))
  have he := dualFlag_length hu v hz i
  constructor
  · intro h
    rw [h,show sqLen 0 = 0 by simp [sqLen]] at he
    exact (by positivity : 0 < 2*(v (2+u))^i.val).ne he
  · rw [he,log_mul (by norm_num) (by positivity),log_pow]
    rfl

variable {K : Type*} [Field K] [NumberField K] {r ζ z I q : K} {n : ℕ}

def shift (E : Type*) [Field E] [NumberField E] := 4*log 8/degree E

abbrev baseEmbedding (v : InfinitePlace (point r q)) : Algebra (base r) ℂ :=
  (v.embedding.comp (algebraMap (base r) (point r q))).toAlgebra

def extendBase (r : K) [Algebra (base r) ℂ] : K →ₐ[base r] ℂ := IsAlgClosed.lift

def dataAt (hr : r^2=3) (ζ : K) (x : point r q) (v : InfinitePlace (point r q)) :
    Herm2 × (Fin 12 → Vec2) :=
  letI := baseEmbedding v
  let g : K →ₐ[base r] ℂ := extendBase r
  let t := fibreRoot (q:=q) g ζ
  let l := fun τ : Fibre r q => splitLog (τ x) (t τ)
  (graph (g r) (g ζ) t (multiplier (shift (point r q)) l),
    dualFlag (rootAt_sq q hr) v (g ζ))

theorem baseEmbedding_root (v : InfinitePlace (point r q)) :
    letI := baseEmbedding v
    ∀ g : K →ₐ[base r] ℂ, v.embedding (rootAt r q) = g r := by
  let _ := baseEmbedding v
  intro g
  exact (g.commutes (⟨r,IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩ : base r)).symm

theorem local_metric (hn : 1 < n) (hl : 27.4 ≤ log n) (hr : r^2=3)
    (hζ : ζ^2-r*ζ+1=0) (hi : I^2 = -1) (he : z^12-1=2*I*n*z^6) (hI : I=2*ζ-r)
    {ε L : ℝ} (hε : 0 < ε) :
    let q := Orbit.coord r ζ z
    let k := Module.finrank (base r) (point r q)
    ∀ x : point r q, x ≠ 0 → cutoff (shift (point r q)) ε < L →
    (∀ v, |rowLog n (rootAt r q) (generator r q) x v-L| < ε) →
    ∀ v : InfinitePlace (point r q),
    let d := dataAt hr ζ x v
    volumeCost d.1 ≤ scaleLog k L (shift (point r q)) + 3*ε ∧
    ∀ i : Fin 12, flagCost d.1 (d.2 i) ≤ flagLog (rootAt r q) i v + (allowance n k + 3*ε) := by
  intro q k x hx hL hrow v d
  let _ := baseEmbedding v
  let g : K →ₐ[base r] ℂ := extendBase r
  let t := fibreRoot (q:=q) g ζ
  let D := shift (point r q)
  let l := fun τ : Fibre r q => splitLog (τ x) (t τ)
  have hk : 2 ≤ k := point_lower hn hr hζ hi he
  have hk' : k ≤ 12 := point_degree hn hζ hi he hI
  have hc : Fintype.card (Fibre r q) = k := fibre_card
  have hg : (g r)^2=3 := by rw [← map_pow,hr,map_ofNat]
  have hz : (g ζ)^2-g r*g ζ+1=0 := by
    simpa only [map_pow,map_sub,map_add,map_one,map_zero,map_mul] using congrArg g hζ
  have hb := allowance_bound hn hl hk hk'
  have hf := (fibre_metric_allowance hn hr hi he hI g).2
  have hlogs (τ : Fibre r q) : |l τ-L| < ε := by
    have h := hrow (InfinitePlace.mk τ.toRingHom)
    rw [row_split hn hr hζ hi he hI g τ hx] at h
    exact h
  have hcard : 2 ≤ Fintype.card (Fibre r q) := by rwa [hc]
  have hw (i : Fibre r q) : exp (2*(L-ε)-D) ≤ multiplier D l i := by
    apply exp_le_exp.mpr
    linarith [(abs_lt.mp (hlogs i)).1]
  have hp := graph_positive (r:=g r) (ζ:=g ζ) hcard (exp_pos _) hw hb.2 hf
  obtain ⟨hj,hs⟩ := graph_cost hg hz hcard hε hL hlogs hb.1 hb.2 hf hp
  rw [hc] at hj
  refine ⟨hj,fun i => ?_⟩
  have hv : (g ζ)^2-v.embedding (rootAt r q)*g ζ+1=0 := by
    rw [baseEmbedding_root v g]; exact hz
  obtain ⟨hne,hfee⟩ := dualFlag_cost (rootAt_sq q hr) v hv i
  rw [← hfee]
  exact hs _ hne

end
end Erdos364.CoverField
