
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




------------------------------- PROOF PART -----------------------
