def echo_text(launch, executable, value):
    return launch([executable, "-I", "-S", "-c",
                   "import json, sys; print(json.dumps([sys.executable, sys.orig_argv[1:], sys.argv[1:]]))",
                   value], shell=False)
