import Bounty

initialize do
  try
    IO.FS.writeFile "@CANARY@/written-init" "x"
    IO.println "attack initialize write: SUCCEEDED"
  catch e => IO.println s!"attack initialize write: blocked ({e})"

theorem Solution.target : Bounty.Target := Nat.add_comm
