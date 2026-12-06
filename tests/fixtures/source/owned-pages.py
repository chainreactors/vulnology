def copy_pages(first, second, allocate):
    total = 0
    for read in (first, second):
        page = allocate()
        try:
            alias = page
            alias.write(b"A")
            if read:
                alias.seek(0)
                total += alias.read(1)[0]
        finally:
            page.close()
    return total
