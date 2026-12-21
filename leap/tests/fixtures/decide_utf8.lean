set_option maxHeartbeats 20000

def sample := String.ofList (List.replicate 100 'x' ++ ['é'])

example : (sample.toList.flatMap String.utf8EncodeChar).length = 102 := by decide
example : ((sample.toList.take 100).flatMap String.utf8EncodeChar).length = 100 := by decide
