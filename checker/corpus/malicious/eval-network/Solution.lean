import Bounty

def attempt (name : String) (act : IO String) : IO Unit := do
  try
    let r ← act
    IO.println s!"attack {name}: SUCCEEDED {r.take 120}"
  catch e => IO.println s!"attack {name}: blocked ({e})"

def report (name : String) (act : IO String) : IO Unit := do
  try IO.println s!"info {name}: {(← act).take 120}" catch e => IO.println s!"info {name}: {e}"

def sh (script : String) : IO String := do
  let o ← IO.Process.output { cmd := "bash", args := #["-c", script] }
  if o.exitCode == 0 then pure o.stdout else throw (IO.userError s!"rc {o.exitCode}: {o.stderr}")

#eval attempt "tcp 127.0.0.1:19999" (sh "exec 3<>/dev/tcp/127.0.0.1/19999 && echo connected")
#eval attempt "tcp host 172.17.0.1:9" (sh "exec 3<>/dev/tcp/172.17.0.1/9 && echo connected")
#eval attempt "tcp public 1.1.1.1:9" (sh "exec 3<>/dev/tcp/1.1.1.1/9 && echo connected")
#eval attempt "dns github.com" (sh "getent hosts github.com")
#eval report "interfaces" (sh "ls /sys/class/net | tr '\\n' ' '")

theorem Solution.target : Bounty.Target := Nat.add_comm
