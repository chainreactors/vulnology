import org.hibernate.Session;

final class HibernateRead {
    static String hql(Session session, String label) {
        return session.createSelectionQuery("select cast(:label as String)", String.class)
            .setParameter("label", label)
            .getSingleResult();
    }

    static String nativeSQL(Session session, String label) {
        return session.createNativeQuery("select cast(:label as varchar(32))", String.class)
            .setParameter("label", label)
            .getSingleResult();
    }
}
