import Proofs.Combinatorics.GNRSTilesMerge
import Proofs.Combinatorics.GNRSDepthFanCount

/-!
# Moving an active rim across a tiled annulus

The common circumference has one edge for each vertex, hence
gluing the whole annulus leaves the Euler parameter unchanged.
All remaining rims are disjoint from the annulus.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Disc

universe u
variable {V U W J K : Type u}
  {S T : Set V} {R H R' : Set (List V)} {L M : List V} {d e n : ℕ}
  {x y : V} {G : SimpleGraph V}
  {P : J → W → W → Prop} {Q : K → W → W → Prop} {X Y : Set W} {f : V → W}

namespace Surface

/-- Count the two directions of each edge on a simple circumference. -/
theorem rim_count [Finite V] (nd : L.Nodup) (long : 3 ≤ L.length) :
    {p : V × V | Border L p.1 p.2}.ncard = 2*(nodes L).ncard := by
  have sep : Disjoint {p : V × V | Next L p.1 p.2} {p : V × V | Next L p.2 p.1} :=
    Set.disjoint_left.mpr fun _ e => Next.asymm e nd long
  change ({p : V × V | Next L p.1 p.2} ∪ {p : V × V | Next L p.2 p.1}).ncard = _
  rw [Set.ncard_union_eq sep,Next.card nd (by omega),Fan.backwards nd long,nodes_ncard nd]
  omega

theorem slide_data [Finite V] (B : Tiles.Ring G T L M) (meet : S ∩ T = nodes L)
    (off : ∀ x y, Rim H x y → x ∉ T) :
    JoinData S T (insert L H) {L,M} (insert M H) d 2 d := by
  have apart (x y : V) : Border L x y → ¬Border M x y :=
    fun a b => Set.disjoint_left.mp B.separate.apart a.left b.left
  have noL (x y : V) : Rim H x y → ¬Border L x y :=
    fun h a => off _ _ h (B.inside a.left)
  have noM (x y : V) : Rim H x y → ¬Border M x y :=
    fun h a => off _ _ h (B.swap.inside a.left)
  have both (x y : V) : Rim (insert L H) x y ∧ Rim {L,M} x y ↔ Border L x y := by
    rw [rim_insert,rim_insert,rim_one]
    constructor
    · rintro ⟨a,b⟩
      exact a.elim id fun h => b.resolve_right (noM x y h)
    exact fun a => ⟨.inl a,.inl a⟩
  have long := B.separate.long
  refine ⟨?_,?_,?_,?_⟩
  · rw [meet]
    exact ⟨L[0]'(by omega),List.getElem_mem _⟩
  · intro x h
    have hx : x ∈ L := meet.subset h
    obtain ⟨y,e⟩ := Next.out (by omega) hx
    exact ⟨y,(both x y).mpr (.inl e)⟩
  · intro x y
    rw [rim_insert,rim_insert,rim_insert,rim_one]
    have a := apart x y
    have b := noL x y
    have c := noM x y
    tauto
  have eq : sharedRims (insert L H) {L,M} = {p : V × V | Border L p.1 p.2} :=
    Set.ext fun _ => both _ _
  rw [eq,rim_count B.separate.first long,meet]

/-- Absorb an annulus whole, replacing the active rim. -/
theorem slide (A : Surface S (insert L H) d) (B : Tiles.Ring G T L M)
    (meet : S ∩ T = nodes L) (off : ∀ x y, Rim H x y → x ∉ T) :
    ∃ C : Surface (S ∪ T) (insert M H) d,
      ∀ x y, C.Edge x y ↔ A.Edge x y ∨ G.Adj x y := by
  let _ := A.finite
  let _ := Finite.of_injective A.label A.injective
  obtain ⟨D,k⟩ := B.model
  obtain ⟨C,h⟩ := A.merge D (slide_data B meet off)
  exact ⟨C,fun x y => (h x y).trans (or_congr Iff.rfl (k x y))⟩

theorem slide_one (A : Surface S {L} d) (B : Tiles.Ring G T L M)
    (meet : S ∩ T = nodes L) :
    ∃ C : Surface (S ∪ T) {M} d,
      ∀ x y, C.Edge x y ↔ A.Edge x y ∨ G.Adj x y := by
  have eq : {L} = (insert L ∅ : Set (List V)) := by simp
  obtain ⟨C,h⟩ := (A.reindex eq).slide B meet (by simp [Rim])
  exact ⟨C.reindex (by simp),h⟩

#print axioms rim_count
#print axioms slide_data
#print axioms slide
#print axioms slide_one

end Surface
end GNRS.Depth
