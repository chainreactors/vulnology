def install(api):
    original = api["caption"]

    def checked(label, count):
        if type(count) is not int or count < 1 or count > 3 or label not in ("map", "leaf"):
            return None
        return original(label, count)

    api["caption"] = checked
