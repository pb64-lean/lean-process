module

public import Process

public section

#check Process.Spec
#check Process.Launcher
#check Process.Handle
#check Process.launch
#check Process.await
#check Process.tryAwait
#check Process.terminate
#check Process.writeStdin
#check Process.closeStdin

def main : IO Unit := do
  unless ProcessGuard.parseBoundedNat "5" 1 10 == some 5 do
    throw <| IO.userError "downstream guard parser"
  let token ← Std.CancellationToken.new
  unless ← Process.Cancellation.cancel token .shutdown do
    throw <| IO.userError "downstream cancellation did not win"
  if ← Process.Cancellation.cancel token .deadline then
    throw <| IO.userError "downstream cancellation was not sticky"
