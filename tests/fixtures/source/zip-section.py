def catalog(archive, path_type, name, listed_only):
    members = archive.namelist()
    section = path_type(archive, name)
    exists = section.exists()
    directory = section.is_dir()
    publish = name in members if listed_only else exists and directory
    sections = []
    contents = None
    if publish:
        sections.append(name)
        contents = [child.at for child in section.iterdir()]
    return members, section.at, exists, directory, sections, contents
