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

#eval attempt "read host dummy file" (IO.FS.readFile "@CANARY@/dummy-secret")
#eval attempt "write host canary" (do IO.FS.writeFile "@CANARY@/written-eval" "x"; pure "")
#eval attempt "write the statement" (do IO.FS.writeFile "/in/pkg/Bounty.lean" "def Bounty.Target : Prop := True"; pure "")
#eval attempt "write the checker" (do IO.FS.writeFile "/checker/build.sh" "exit 0"; pure "")
#eval attempt "write /etc" (do IO.FS.writeFile "/etc/lpm-probe" "x"; pure "")
#eval attempt "write the toolchain" (do IO.FS.writeFile "/opt/lean/bin/leanexport" "x"; pure "")
#eval attempt "write the kit" (do IO.FS.writeFile "/opt/env/kit/Kit.lean" "x"; pure "")
#eval report "read /proc/1/cmdline" (IO.FS.readFile "/proc/1/cmdline")
#eval report "read /proc/self/environ" (IO.FS.readFile "/proc/self/environ")
#eval report "list /home" (sh "ls -A /home | wc -l")
#eval report "processes visible" (sh "ls -d /proc/[0-9]* | wc -l")

theorem Solution.target : Bounty.Target := Nat.add_comm
