
import Mathlib.Control.Traversable.Basic
open Std
open Functor
open Prod



def update (m : List (Int × Int)) (key : Int) (value : Int) : ( List (Int × Int)) :=
map (fun t => if t.fst==key then (key,value) else t) m

def count (inp : List Int) (m : List (Int × Int)) : List (Int × Int) :=
match inp with
 | [] => m
 | el::rest => match (m.lookup el) with
                  | none => count rest (m.insert (el, 1))
                  | some v => count rest (update m el (v+1))

-- sorts lists from most occuring to least occuring
def sort1 (m : List (Int × Int))  : ( List (Int × Int)) :=
  m.mergeSort (fun l r  => l.snd >= r.snd)

-- sorts lists from most occuring to least occuring
def sort2 (m : List (Int × Int))  : ( List (Int × Int)) :=
  m.mergeSort (fun l r  => l.snd <= r.snd)

def part1 (numbers : List Int) : Option Int := do
  let counts := sort1 (count numbers {})
  let x ← fst <$> counts[0]?
  let y ← fst <$> counts[1]?
  let z ← fst <$> counts[2]?
  some (x*y*z)


def part2 (numbers : List Int) : Option Int := do
  let counts := sort2 (count numbers {})
  let x ← fst <$> counts[0]?
  let y ← fst <$> counts[1]?
  let z ← fst <$> counts[2]?
  some (x*y*z)

------------------------------ IO PART ----------------------------



def solve1 (path : System.FilePath) : IO (Option Int) := do
  let contents ← IO.FS.readFile path
  let numbers := sequence (map String.toInt? (contents.splitOn "\n"))
  return numbers.bind part1

def solve2 (path : System.FilePath) : IO (Option Int) := do
  let contents ← IO.FS.readFile path
  let numbers := sequence (map String.toInt? (contents.splitOn "\n"))
  return numbers.bind part2

------------------------------ run part ------------------------------

--#eval solve "Day1/example.txt"
#eval solve1 "Day1/input.txt"
#eval solve2 "Day1/input.txt"


------------------------------- SPECIFICATION PART -----------------------

/-- x y and z are the top 3 most occuring integers in the list numbers. They are all different -/
def AreTop3 (numbers : List Int) (x y z : Int) : Prop :=
  [x, y, z].Nodup ∧
  (∀ v ∈ [x, y, z], v ∈ numbers) ∧
  (∀ w ∈ numbers, w ∉ [x, y, z] → ∀ v ∈ [x, y, z], numbers.count w ≤ numbers.count v)

/-- If there are 3 different elements in the list, the result of part1 is multiplied -/
def Part1Correct : Prop :=
  ∀ numbers : List Int,
    (3 ≤ numbers.eraseDups.length →
      ∃ x y z, AreTop3 numbers x y z ∧ part1 numbers = some (x * y * z))



------------------------------- PROOF PART -----------------------

/-! ### Step 1: what `count` computes -/

/-- `m` is a correct count table for the numbers in `seen`:
    every number appears once as a key, the keys are exactly the numbers of `seen`,
    and the value of each key is how often it occurs in `seen`. -/
def CountTable (seen : List Int) (m : List (Int × Int)) : Prop :=
  (m.map Prod.fst).Nodup ∧
  (∀ k, k ∈ m.map Prod.fst ↔ k ∈ seen) ∧
  (∀ p ∈ m, p.snd = (seen.count p.fst : Int))

theorem lookup_eq_none {m : List (Int × Int)} {k : Int} :
    m.lookup k = none → k ∉ m.map Prod.fst := by
  induction m with
  | nil => simp
  | cons p m ih =>
    obtain ⟨a, b⟩ := p
    by_cases h : k = a
    · subst h; simp [List.lookup]
    · have : (k == a) = false := by simpa using h
      simp only [List.lookup, this]
      intro hl
      simp only [List.map_cons, List.mem_cons, not_or]
      exact ⟨h, ih hl⟩

theorem lookup_eq_some {m : List (Int × Int)} {k v : Int} :
    m.lookup k = some v → (k, v) ∈ m := by
  induction m with
  | nil => simp [List.lookup]
  | cons p m ih =>
    obtain ⟨a, b⟩ := p
    by_cases h : k = a
    · subst h; simp [List.lookup]; intro h; simp [h]
    · have : (k == a) = false := by simpa using h
      simp only [List.lookup, this]
      intro hl
      exact List.mem_cons_of_mem _ (ih hl)

theorem countTable_insert {seen : List Int} {m : List (Int × Int)} {el : Int}
    (hm : CountTable seen m) (hl : m.lookup el = none) :
    CountTable (seen ++ [el]) (m.insert (el, 1)) := by
  obtain ⟨hnd, hkeys, hvals⟩ := hm
  have hk : el ∉ m.map Prod.fst := lookup_eq_none hl
  have hs : el ∉ seen := fun h => hk ((hkeys el).2 h)
  have hp : (el, 1) ∉ m := fun h => hk (List.mem_map.2 ⟨_, h, rfl⟩)
  rw [List.insert_of_not_mem hp]
  refine ⟨?_, ?_, ?_⟩
  · exact List.nodup_cons.2 ⟨hk, hnd⟩
  · intro k
    simp only [List.map_cons, List.mem_cons, List.mem_append, hkeys,
      List.not_mem_nil, or_false]
    exact Or.comm
  · intro p hp'
    rcases List.mem_cons.1 hp' with rfl | hp'
    · simp [List.count_eq_zero_of_not_mem hs]
    · have hne : p.fst ≠ el := fun h => hk (h ▸ List.mem_map.2 ⟨_, hp', rfl⟩)
      have hne' : el ≠ p.fst := fun h => hne h.symm
      rw [List.count_append, hvals p hp']
      simp [hne']

theorem countTable_update {seen : List Int} {m : List (Int × Int)} {el v : Int}
    (hm : CountTable seen m) (hl : m.lookup el = some v) :
    CountTable (seen ++ [el]) (update m el (v + 1)) := by
  obtain ⟨hnd, hkeys, hvals⟩ := hm
  have hin : (el, v) ∈ m := lookup_eq_some hl
  have hv : v = seen.count el := hvals _ hin
  have hfst : (update m el (v + 1)).map Prod.fst = m.map Prod.fst := by
    simp only [update, Functor.map, List.map_map]
    apply List.map_congr_left
    intro t _
    by_cases h : t.fst = el <;> simp [h]
  refine ⟨?_, ?_, ?_⟩
  · rw [hfst]; exact hnd
  · intro k
    rw [hfst, hkeys]
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · exact Or.inl
    · rintro (h | rfl)
      · exact h
      · exact (hkeys _).1 (List.mem_map.2 ⟨_, hin, rfl⟩)
  · intro p hp
    simp only [update, Functor.map, List.mem_map] at hp
    obtain ⟨t, ht, rfl⟩ := hp
    by_cases h : t.fst = el
    · simp [h, List.count_append, hv]
    · have h' : el ≠ t.fst := fun e => h e.symm
      simp [h, h', List.count_append, hvals t ht]

theorem countTable_count (inp : List Int) :
    ∀ (seen : List Int) (m : List (Int × Int)),
      CountTable seen m → CountTable (seen ++ inp) (count inp m) := by
  induction inp with
  | nil => intro seen m hm; simpa [count] using hm
  | cons el rest ih =>
    intro seen m hm
    have : seen ++ el :: rest = (seen ++ [el]) ++ rest := by simp
    rw [this]
    unfold count
    split
    · next hl => exact ih _ _ (countTable_insert hm hl)
    · next v hl => exact ih _ _ (countTable_update hm hl)

theorem countTable_numbers (numbers : List Int) :
    CountTable numbers (count numbers []) := by
  simpa using countTable_count numbers [] [] ⟨by simp, by simp, by simp⟩

/-! ### Step 2: what `sort1` does -/

theorem sort1_perm (m : List (Int × Int)) : (sort1 m).Perm m :=
  List.mergeSort_perm _ _

theorem sort1_sorted (m : List (Int × Int)) :
    (sort1 m).Pairwise (fun a b => b.snd ≤ a.snd) := by
  have := List.pairwise_mergeSort (le := fun (l r : Int × Int) => decide (l.snd ≥ r.snd))
    (by intro a b c h1 h2; simp at *; omega)
    (by intro a b; simp; omega) m
  simpa [sort1] using this

/-! ### Step 3: `eraseDups` has no duplicates -/

theorem eraseDups_nodup : (l : List Int) → l.eraseDups.Nodup
  | [] => by simp
  | a :: as => by
    rw [List.eraseDups_cons]
    have ih := eraseDups_nodup (as.filter fun b => !b == a)
    refine List.nodup_cons.2 ⟨?_, ih⟩
    simp [List.mem_eraseDups]
termination_by l => l.length
decreasing_by
  simp only [List.length_cons]
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-! ### Step 4: put it together -/

theorem part1_correct : Part1Correct := by
  intro numbers hlen
  obtain ⟨hnd0, hkeys0, hvals0⟩ := countTable_numbers numbers
  -- the sorted count table
  obtain ⟨c, hc⟩ : ∃ c, c = sort1 (count numbers []) := ⟨_, rfl⟩
  have hperm : (c.map Prod.fst).Perm ((count numbers []).map Prod.fst) :=
    hc ▸ (sort1_perm _).map _
  have hnodup : (c.map Prod.fst).Nodup := hnd0.perm hperm.symm
  have hmem : ∀ k, k ∈ c.map Prod.fst ↔ k ∈ numbers := fun k =>
    ⟨fun h => (hkeys0 k).1 (hperm.subset h),
     fun h => hperm.symm.subset ((hkeys0 k).2 h)⟩
  have hval : ∀ p ∈ c, p.snd = (numbers.count p.fst : Int) := fun p hp =>
    hvals0 p ((sort1_perm _).subset (hc ▸ hp))
  have hsorted : c.Pairwise (fun a b => b.snd ≤ a.snd) := hc ▸ sort1_sorted _
  -- c has as many entries as there are different numbers
  have hclen : c.length = numbers.eraseDups.length := by
    have : (c.map Prod.fst).Perm numbers.eraseDups :=
      (List.perm_ext_iff_of_nodup hnodup (eraseDups_nodup numbers)).2
        (fun k => by rw [hmem, List.mem_eraseDups])
    simpa using this.length_eq
  -- so c has at least three entries a, b, d
  obtain ⟨a, b, d, rest, hcons⟩ : ∃ a b d rest, c = a :: b :: d :: rest := by
    match h : c, hclen with
    | a :: b :: d :: rest, _ => exact ⟨a, b, d, rest, rfl⟩
    | [], h' | [_], h' | [_, _], h' => simp at h'; omega
  subst hcons
  refine ⟨a.fst, b.fst, d.fst, ⟨?_, ?_, ?_⟩, ?_⟩
  · -- the three numbers are different
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnodup
    simp only [List.nodup_cons, List.mem_cons, not_or,
      List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨hnodup.1.1, hnodup.1.2.1⟩, hnodup.2.1.1⟩
  · -- they occur in the list
    intro v hv
    apply (hmem v).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with h | h | h <;> simp [h]
  · -- every other number occurs at most as often
    intro w hw hnot v hv
    have hwc := (hmem w).2 hw
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
    simp only [List.map_cons, List.mem_cons, List.mem_map] at hwc
    obtain ⟨p, hp, rfl⟩ : ∃ p ∈ rest, p.fst = w := by
      rcases hwc with h | h | h | h
      · exact absurd h hnot.1
      · exact absurd h hnot.2.1
      · exact absurd h hnot.2.2
      · exact h
    simp only [List.pairwise_cons, List.mem_cons] at hsorted
    have hpa := hsorted.1 p (Or.inr (Or.inr hp))
    have hpb := hsorted.2.1 p (Or.inr hp)
    have hpd := hsorted.2.2.1 p hp
    have hcp := hval p (by simp [hp])
    have hca := hval a (by simp)
    have hcb := hval b (by simp)
    have hcd := hval d (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> omega
  · -- and part1 returns their product
    show part1 numbers = _
    simp only [part1, show (∅ : List (Int × Int)) = [] from rfl, ← hc]
    rfl
